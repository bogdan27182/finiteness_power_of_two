.DEFAULT_GOAL := check
.PHONY: check check-v2 check-v3 lean-cache lean
check: check-v2 check-v3
check-v2:
	$(MAKE) -C v2 check
check-v3:
	$(MAKE) -C v3/verification quick
lean-cache:
	bash v3/lean/verify.sh cache
lean:
	bash v3/lean/verify.sh paper
