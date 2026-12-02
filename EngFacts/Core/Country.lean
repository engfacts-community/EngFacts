/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
/-!
# Countries and jurisdictions

## Main definitions

* `iso3166Alpha2`: the two-letter country codes of ISO 3166-1.
* `Country`: a code of that list; `Country.parse?` reads one.
* `Jurisdiction`: where a text has legal force.

## Main statements

* `Country.parse?_code`: reading the code of a country gives that country.

## Implementation notes

The country is data, a parameter of rules and certificates: a regulation of
another country is another value, not another type. Codes come from
`iso3166.tab` of the IANA time zone database (public domain), read on
2 December 2026. ISO 3166 changes: a code may be added or withdrawn. Only Lean
core (`Init`) is imported.

## Tags

country, ISO 3166, jurisdiction
-/

namespace EngFacts

/-- The two-letter country codes of ISO 3166-1. -/
def iso3166Alpha2 : List String :=
  [ "AD", "AE", "AF", "AG", "AI", "AL", "AM", "AO", "AQ", "AR", "AS", "AT", "AU", "AW",
    "AX", "AZ", "BA", "BB", "BD", "BE", "BF", "BG", "BH", "BI", "BJ", "BL", "BM", "BN",
    "BO", "BQ", "BR", "BS", "BT", "BV", "BW", "BY", "BZ", "CA", "CC", "CD", "CF", "CG",
    "CH", "CI", "CK", "CL", "CM", "CN", "CO", "CR", "CU", "CV", "CW", "CX", "CY", "CZ",
    "DE", "DJ", "DK", "DM", "DO", "DZ", "EC", "EE", "EG", "EH", "ER", "ES", "ET", "FI",
    "FJ", "FK", "FM", "FO", "FR", "GA", "GB", "GD", "GE", "GF", "GG", "GH", "GI", "GL",
    "GM", "GN", "GP", "GQ", "GR", "GS", "GT", "GU", "GW", "GY", "HK", "HM", "HN", "HR",
    "HT", "HU", "ID", "IE", "IL", "IM", "IN", "IO", "IQ", "IR", "IS", "IT", "JE", "JM",
    "JO", "JP", "KE", "KG", "KH", "KI", "KM", "KN", "KP", "KR", "KW", "KY", "KZ", "LA",
    "LB", "LC", "LI", "LK", "LR", "LS", "LT", "LU", "LV", "LY", "MA", "MC", "MD", "ME",
    "MF", "MG", "MH", "MK", "ML", "MM", "MN", "MO", "MP", "MQ", "MR", "MS", "MT", "MU",
    "MV", "MW", "MX", "MY", "MZ", "NA", "NC", "NE", "NF", "NG", "NI", "NL", "NO", "NP",
    "NR", "NU", "NZ", "OM", "PA", "PE", "PF", "PG", "PH", "PK", "PL", "PM", "PN", "PR",
    "PS", "PT", "PW", "PY", "QA", "RE", "RO", "RS", "RU", "RW", "SA", "SB", "SC", "SD",
    "SE", "SG", "SH", "SI", "SJ", "SK", "SL", "SM", "SN", "SO", "SR", "SS", "ST", "SV",
    "SX", "SY", "SZ", "TC", "TD", "TF", "TG", "TH", "TJ", "TK", "TL", "TM", "TN", "TO",
    "TR", "TT", "TV", "TW", "TZ", "UA", "UG", "UM", "US", "UY", "UZ", "VA", "VC", "VE",
    "VG", "VI", "VN", "VU", "WF", "WS", "YE", "YT", "ZA", "ZM", "ZW" ]

/-- A country, by its ISO 3166-1 two-letter code. -/
structure Country where
  /-- Upper-case two-letter code. -/
  code : String
  /-- The code is in the list. -/
  valid : iso3166Alpha2.contains code = true
  deriving DecidableEq, Repr

/-- The country with this code, if there is one. -/
def Country.parse? (s : String) : Option Country :=
  if h : iso3166Alpha2.contains s = true then some ⟨s, h⟩ else none

/-- Reading the code of a country gives that country. -/
theorem Country.parse?_code (c : Country) : Country.parse? c.code = some c := by
  unfold Country.parse?
  rw [dite_eq_left c.valid]

/-- France. -/
def Country.france : Country := ⟨"FR", by decide +kernel⟩

/-- United States. -/
def Country.unitedStates : Country := ⟨"US", by decide +kernel⟩

/-- Where a text has legal force. -/
inductive Jurisdiction where
  /-- A country. -/
  | country (c : Country)
  /-- The European Union. -/
  | europeanUnion
  /-- None by itself: for example a standard, until a law refers to it. -/
  | none
  deriving DecidableEq, Repr

end EngFacts
