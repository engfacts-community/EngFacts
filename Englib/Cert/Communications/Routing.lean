/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Communications.Routing

/-!
# Route certificates (JSON)

A `route` certificate claims that no route between two places is shorter.

```json
{ "kind": "route", "links": [{"a": 0, "b": 1, "length": {}}], "route": [0,
  1],
  "prices": [{}, {}] }
```

## Main definitions

* `Cert.RouteLit`, `Cert.VerifiedRoute`, `Cert.verifyRouteJson`.

## Main statements

* `Cert.VerifiedRoute.shortest`: what is proved.

## Implementation notes

Lengths are fixed and add up.

## Tags

certificate, JSON, shortest path
-/

open Lean

namespace Englib.Cert

/-- A link (raw). -/
structure RouteLinkLit where
  /-- Start. -/
  a : Nat
  /-- End. -/
  b : Nat
  /-- Length. -/
  length : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure RouteLit where
  /-- Must be `"route"`. -/
  kind : String
  /-- One-way links. -/
  links : Array RouteLinkLit
  /-- Places of the route, in order. -/
  route : Array Nat
  /-- Price of each place. -/
  prices : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified route certificate. -/
structure VerifiedRoute where
  /-- The network. -/
  data : Routing.Network
  /-- The links of the route. -/
  route : List (ℕ × ℕ × ℚ)
  /-- Start. -/
  start : ℕ
  /-- End. -/
  finish : ℕ
  /-- Prices. -/
  prices : ℕ → ℚ
  /-- **Proof** of the check. -/
  ok : data.Check route start finish prices

/-- **No route is shorter.** -/
theorem VerifiedRoute.shortest (V : VerifiedRoute) {r : List (ℕ × ℕ × ℚ)}
    (h : V.data.IsRoute r V.start V.finish) :
    Routing.Network.length V.route ≤ Routing.Network.length r :=
  Routing.Network.shortest V.ok h

/-- Validate a raw `route` certificate. -/
def verifyRoute (c : RouteLit) : Except String VerifiedRoute := do
  unless c.kind = "route" do throw s!"kind: expected \"route\", got \"{c.kind}\""
  let n := c.prices.size
  checkVector "prices" c.prices n
  for l in c.links, i in [0:c.links.size] do
    checkVector s!"links[{i}]" #[l.length] 1
    unless l.a < n ∧ l.b < n do throw s!"links[{i}]: a place has no price"
  let links := c.links.toList.map fun l => (l.a, l.b, l.length.toRat)
  let g : Routing.Network := ⟨links⟩
  let prices := vecEntry c.prices
  if c.route.size < 2 then throw "route: fewer than two places"
  let start := c.route.getD 0 0
  let finish := c.route.getD (c.route.size - 1) 0
  let steps := c.route.toList.zip (c.route.toList.drop 1)
  let route ← steps.mapM fun (a, b) =>
    match links.filter (fun l => l.1 = a ∧ l.2.1 = b ∧ l.2.2 = prices b - prices a) with
    | l :: _ => pure l
    | [] => throw s!"route: no link from {a} to {b} with the length of its prices"
  if h : g.Check route start finish prices then pure ⟨g, route, start, finish, prices, h⟩
  else
    if let some l := links.find? fun l => decide (l.2.2 < prices l.2.1 - prices l.1) then
      throw s!"the link from {l.1} to {l.2.1} is shorter than its prices: there is a shorter way"
    throw "refused"

/-- Parse a JSON string and `verifyRoute` it. -/
def verifyRouteJson (s : String) : Except String VerifiedRoute := do
  let j ← Json.parse s
  let c ← fromJson? (α := RouteLit) j
  verifyRoute c

end Englib.Cert
