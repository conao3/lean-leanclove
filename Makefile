# Run inside the dev shell: `nix develop -c make check`.

.PHONY: build test format format-check proof-check audit check

build:
	lake build --wfail LeanClove LeanCloveTest
	leankeel --output text source check-source --config leankeel.toml --paths LeanClove.lean LeanClove LeanCloveTest.lean LeanCloveAudit.lean

test: build
	lake test

format:
	treefmt

format-check:
	treefmt --ci

proof-check:
	@status=0; grep -nErw --include='*.lean' 'sorry|admit' LeanClove LeanClove.lean LeanCloveTest.lean LeanCloveAudit.lean || status=$$?; \
	  if [ "$$status" -eq 0 ]; then echo "Proof placeholders are not allowed."; exit 1; fi; \
	  test "$$status" -eq 1

audit: proof-check test
	lake env lean LeanCloveAudit.lean

check: format-check audit
