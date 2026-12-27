/- Bisection witnesses from scripts/direct/full_moment.py. -/
import FalconQ64.Cert.FullMomentDisplay

set_option autoImplicit false

namespace FalconQ64.Cert.FullMoment

open DirectMoment (Tree)

/-- 51 boxes, maximum depth 18. -/
def tree_80_512 : Tree :=
  (.splitV (.splitV (.splitD (.splitV (.splitV .leaf .leaf) .leaf) (.splitV (.splitV .leaf .leaf)
    (.splitV .leaf .leaf))) (.splitD (.splitV .leaf (.splitV .leaf .leaf)) (.splitV (.splitV .leaf
    .leaf) .leaf))) (.splitV (.splitD (.splitV .leaf .leaf) (.splitV .leaf .leaf)) (.splitD (.splitV
    .leaf (.splitV .leaf (.splitD .leaf (.splitV .leaf .leaf)))) (.splitV .leaf (.splitV .leaf
    (.splitD (.splitV .leaf (.splitV .leaf (.splitD (.splitV .leaf (.splitV .leaf .leaf)) (.splitV
    .leaf (.splitV .leaf (.splitD (.splitV .leaf (.splitV .leaf (.splitD (.splitV .leaf (.splitV
    .leaf (.splitD .leaf .leaf))) .leaf))) (.splitV .leaf .leaf))))))) (.splitV .leaf (.splitV
    (.splitD .leaf .leaf) (.splitD (.splitV .leaf (.splitV .leaf (.splitD .leaf .leaf))) (.splitV
    .leaf (.splitV .leaf (.splitD .leaf .leaf))))))))))))

theorem tree_80_512_display : Display.checkDisplay .n512 80 8982936 tree_80_512 = true := by
  decide +kernel

theorem tree_80_512_rounded : Display.Rounded .n512 80 8982936 tree_80_512 :=
  Display.rounded tree_80_512_display (by decide +kernel)

theorem tree_80_512_ok : root .n512 80 9 tree_80_512 = true :=
  Display.root_of_display tree_80_512_display (by decide +kernel)

/-- 3 boxes, maximum depth 2. -/
def tree_84_512 : Tree :=
  (.splitV .leaf (.splitV .leaf .leaf))

theorem tree_84_512_display : Display.checkDisplay .n512 84 5545992 tree_84_512 = true := by
  decide +kernel

theorem tree_84_512_rounded : Display.Rounded .n512 84 5545992 tree_84_512 :=
  Display.rounded tree_84_512_display (by decide +kernel)

theorem tree_84_512_ok : root .n512 84 6 tree_84_512 = true :=
  Display.root_of_display tree_84_512_display (by decide +kernel)

/-- 84 boxes, maximum depth 14. -/
def tree_80_1024 : Tree :=
  (.splitV (.splitV (.splitD (.splitV (.splitV (.splitD (.splitV .leaf (.splitV .leaf .leaf))
    (.splitV .leaf .leaf)) (.splitD (.splitV (.splitV (.splitD (.splitV (.splitV .leaf (.splitD
    .leaf .leaf)) (.splitV (.splitD (.splitV (.splitV .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)
    .leaf) .leaf) (.splitV .leaf .leaf))) (.splitV (.splitD .leaf .leaf) (.splitD (.splitV .leaf
    (.splitV .leaf (.splitD (.splitV .leaf .leaf) .leaf))) (.splitV .leaf .leaf)))) (.splitV
    (.splitV (.splitD (.splitV .leaf .leaf) (.splitV (.splitV (.splitD .leaf .leaf) .leaf) .leaf))
    (.splitD .leaf .leaf)) (.splitV (.splitD (.splitV (.splitV .leaf .leaf) .leaf) (.splitV (.splitV
    .leaf (.splitD .leaf (.splitV .leaf (.splitV .leaf .leaf)))) (.splitV .leaf .leaf))) (.splitD
    (.splitV .leaf .leaf) .leaf)))) (.splitD (.splitV (.splitV (.splitD .leaf .leaf) .leaf) (.splitV
    (.splitD .leaf .leaf) .leaf)) (.splitV (.splitV (.splitD .leaf .leaf) (.splitD .leaf (.splitV
    (.splitV .leaf .leaf) .leaf))) (.splitV .leaf .leaf)))) (.splitV (.splitD (.splitV (.splitV
    .leaf .leaf) (.splitV (.splitD (.splitV .leaf .leaf) .leaf) .leaf)) (.splitV (.splitV (.splitD
    .leaf (.splitV .leaf .leaf)) .leaf) .leaf)) (.splitD (.splitV .leaf (.splitV (.splitD (.splitV
    .leaf .leaf) .leaf) .leaf)) (.splitV (.splitV (.splitD .leaf .leaf) .leaf) (.splitV .leaf
    (.splitD .leaf .leaf))))))

theorem tree_80_1024_display : Display.checkDisplay .n1024 80 7999686 tree_80_1024 = true := by
  decide +kernel

theorem tree_80_1024_rounded : Display.Rounded .n1024 80 7999686 tree_80_1024 :=
  Display.rounded tree_80_1024_display (by decide +kernel)

theorem tree_80_1024_ok : root .n1024 80 8 tree_80_1024 = true :=
  Display.root_of_display tree_80_1024_display (by decide +kernel)

/-- 1 boxes, maximum depth 0. -/
def tree_84_1024 : Tree :=
  .leaf

theorem tree_84_1024_display : Display.checkDisplay .n1024 84 5796665 tree_84_1024 = true := by
  decide +kernel

theorem tree_84_1024_rounded : Display.Rounded .n1024 84 5796665 tree_84_1024 :=
  Display.rounded tree_84_1024_display (by decide +kernel)

theorem tree_84_1024_ok : root .n1024 84 6 tree_84_1024 = true :=
  Display.root_of_display tree_84_1024_display (by decide +kernel)

end FalconQ64.Cert.FullMoment
