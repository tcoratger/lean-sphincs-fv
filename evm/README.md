These EVM tools take the parameters of the scheme from [sphincs.py](sphincs.py): [gen.py](gen.py) checks that the numeric ones equal those of [scripts/scheme.py](../scripts/scheme.py), and the context string and the address types are sphincs.py's alone.
After a change (Python needs pycryptodome):

```sh
python3 scripts/check.py --write     # the verifier, its tests, the statements Lean checks
python3 evm/gen.py --measure         # the gas of the verifier (needs Foundry)
cd formal && lake exe cache get && lake build && cd .. && python3 scripts/check.py --built
python3 scripts/check.py             # fails if a generated file or the recorded build is stale
```
