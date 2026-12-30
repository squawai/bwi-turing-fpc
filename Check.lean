import BetaEtaVersion
import BMI

/-! # 主定理の文面の確認

  定義を読むのに要るのは次のものだけである。
  - `BWI.lean` の `Term`・`count`・`Closed`・`Step`・`Star`
  - `BetaVersion.lean` の `LTerm`・`tr` と β 簡約、`BetaEtaVersion.lean` の η 簡約と βη 簡約
  - `BMI.lean` の `Term`・`Step`・`Red`・`count` -/

/-- BWI の閉項 F で Fx →* x(Fx) となるものはない。 -/
example : ¬ ∃ F : BWI.Term, BWI.Closed F ∧
    BWI.Red (.app F .x) (.app .x (.app F .x)) :=
  HeadProof.not_exists_turing_fpc

/-- BMI の閉項 F で Fx →* x(Fx) となるものはない（M を WI に置き換える別証明）。 -/
example : ¬ ∃ F : BMI.Term, BMI.count F = 0 ∧
    BMI.Red (.app F .x) (.app .x (.app F .x)) :=
  fun ⟨F, closed, h⟩ => BMI.no_turing_fpc F closed h

open BWI.Beta in
/-- BWI の閉項 F で ⟦F⟧x →βη* x(⟦F⟧x) となるものはない。 -/
example : ¬ ∃ F : BWI.Term, BWI.Closed F ∧
    BERed (.app (tr F) .x) (.app .x (.app (tr F) .x)) :=
  not_exists_turing_fpc_betaEta

open BWI.Beta in
/-- BWI の閉項 F で ⟦F⟧x →β* x(⟦F⟧x) となるものはない。 -/
example : ¬ ∃ F : BWI.Term, BWI.Closed F ∧
    BRed (.app (tr F) .x) (.app .x (.app (tr F) .x)) :=
  not_exists_turing_fpc_beta

#print axioms HeadProof.not_exists_turing_fpc
#print axioms BMI.no_turing_fpc
#print axioms BWI.Beta.not_exists_turing_fpc_betaEta
#print axioms BWI.Beta.not_exists_turing_fpc_beta
