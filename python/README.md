# engfacts-cert

Python producers for [EngFacts](https://engfacts-community.github.io/EngFacts/)
certificates: exact rational JSON that the Lean checker verifies. Standard
library only.

```bash
pip install "engfacts-cert @ git+https://github.com/engfacts-community/EngFacts@v0.4.0#subdirectory=python"
```

```python
from fractions import Fraction as F
from engfacts_cert import cash_flow_certificate, check

cert = cash_flow_certificate([-12000] + [900] * 20, discount_rate=F(1, 25))
# check() needs a built EngFacts checkout: export ENGFACTS_HOME=/path/to/EngFacts
print(check([cert])[0])
```

Certificates can also be checked in GitHub Actions without a local Lean
installation:

```yaml
- uses: engfacts-community/EngFacts@v0.4.0
  with:
    certificates: certificates/*.json
```

The producers are untrusted: only the Lean checker decides. A verified
certificate is a statement about the stated mathematical model, not about the
safety of a real structure or system; read the
[disclaimer](https://engfacts-community.github.io/EngFacts/disclaimer.html).
