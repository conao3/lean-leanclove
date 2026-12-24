# Run inside the dev shell: `nix develop -c make check`.

.DEFAULT_GOAL := check

.PHONY: toolchain-check
toolchain-check:
	@expected="$$(sed -n 's/^leanprover\/lean4:v//p' lean-toolchain)"; \
	  actual="$$(lean --version | sed -n 's/.*version \([0-9.]*\).*/\1/p')"; \
	  if [ -z "$$expected" ] || [ "$$actual" != "$$expected" ]; then \
	    echo "Lean version mismatch: lean-toolchain expects '$$expected', got '$$actual'" >&2; \
	    exit 1; \
	  fi
	cmp lean-toolchain audit/lean-toolchain

.PHONY: build
build:
	lake build --wfail Leanclove LeancloveTest

.PHONY: lint
lint: build
	leankeel --output text source check-source --config leankeel.toml --paths Leanclove.lean Leanclove LeancloveTest.lean

.PHONY: test
test: build
	lake test

.PHONY: format
format:
	treefmt

.PHONY: format-check
format-check:
	treefmt --ci
	git diff --check

.PHONY: consumer-check
consumer-check: build
	bash scripts/consumer-check.sh

# Mutation audit of the theorems with leanassay; slow and networked, so not part of `check`.
.PHONY: audit
audit: toolchain-check
	lake -d audit build --wfail

.PHONY: verify
verify: toolchain-check lint test consumer-check

.PHONY: check
check: format-check verify
