import Leanassay
import Leanclove.Seq

-- leanassay re-elaborates mutants without the source file's `universe` commands.
set_option autoImplicit true

-- Mutates the library definitions themselves; the instances in `Audit.Spec` are replaced as a whole.
#assay Leanclove.concat using Leanclove.last_concat
#assay Leanclove.takeWhile Leanclove.dropWhile using Leanclove.takeWhile_append_dropWhile
#assay Leanclove.every? using Leanclove.every_eq_true_iff
#assay Leanclove.notAny? using Leanclove.notAny_eq_true_iff
