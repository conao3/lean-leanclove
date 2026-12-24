import Leanassay
import Leanclove.Seq

-- leanassay re-elaborates mutants without the source file's `universe` commands.
set_option autoImplicit true

-- Mutates the library definitions themselves; the instances in `Audit.Spec` are replaced as a whole.
#assay Leanclove.partition using Leanclove.length_partition Leanclove.flatten_partition
#assay Leanclove.interleave using Leanclove.interleave_cons_cons Leanclove.length_interleave
#assay Leanclove.dedupe using Leanclove.dedupe_singleton Leanclove.mem_dedupe
#assay Leanclove.iterate using Leanclove.length_iterate Leanclove.nth_iterate
