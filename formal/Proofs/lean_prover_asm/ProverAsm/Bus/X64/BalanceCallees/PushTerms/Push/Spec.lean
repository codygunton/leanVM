module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Sum
public import ProverAsm.Heavy

/-!
# `leaf::push_terms` meets `PushTermsSpec`

`spec_of`: from the entry to the coordinate's arm (`entry_step`), the arm to `done` (`const_step`, the five
`add_term` arms, the `Sum` arm and its loop, given the contract for the lower children), then the return
(`done_step`). `spec_all`: every coordinate, by induction on its height. `push_terms_spec`: the contract, with
`add_term`'s (`add_term_spec`, from `grow_one`'s) for `Sg + 32` bytes of stack.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Model.Bus.Leaves (Term Coord pushTerms)
open ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm (AddTermSpec add_term_spec)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sg : Nat}

/-- **`push_terms` meets `SpecI` for `c`**, given it for every lower coordinate. -/
theorem spec_of (hp : Placed pcode k) (hat : AddTermSpec rt (Sg + 32)) (hSg : Sg + 144 ≤ S) {c : Coord}
    (hrec : ∀ c' : Coord, c'.height < c.height → SpecI rt S c') : SpecI rt S c := by
  intro σ0 w pub ts kc tp cap inputs m0 hpre
  have h := Facts.of_pre hpre
  have hS : 112 ≤ stk S c := by unfold stk; omega
  have hSg' : Sg + 144 ≤ stk S c := by unfold stk; omega
  have hl : Kraken.label! pushTermsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have fin : ∀ st, (∃ g', AtP k m0 σ0 (stk S c) tp cap done
      (fun _ d => Acc rt σ0 m0 tp cap (pushTerms pub w c (ts, kc)) d) g' st) →
      Eventually (step1 Host.exe) (fun st' => (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        PostI rt S σ0 c w pub ts kc tp cap m0 st'.data) ∨ AtStop st') st := fun st ⟨g, hA⟩ =>
    Eventually.mono (h.done_step hp hS hA) fun _ h => .inl h
  have fin2 : ∀ st, ((∃ g', AtP k m0 σ0 (stk S c) tp cap done
      (fun _ d => Acc rt σ0 m0 tp cap (pushTerms pub w c (ts, kc)) d) g' st) ∨ AtStop st) →
      Eventually (step1 Host.exe) (fun st' => (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        PostI rt S σ0 c w pub ts kc tp cap m0 st'.data) ∨ AtStop st') st := fun st h =>
    h.elim (fin st) fun h => .done _ (.inr h)
  refine Eventually.bind (h.entry_step hp hS) fun st ⟨g, hA⟩ => ?_
  cases c with
  | const v => exact Eventually.bind (h.const_step hp hS rfl hA) fin
  | col i => exact Eventually.bind (h.col_step hp hS hat hSg' rfl hA) fin2
  | scaled i x => exact Eventually.bind (h.scaled_step hp hS hat hSg' rfl hA) fin2
  | prod i j x => exact Eventually.bind (h.prod_step hp hS hat hSg' rfl hA) fin2
  | index => exact Eventually.bind (h.index_step hp hS hat hSg' rfl hA) fin2
  | publicCol s => exact Eventually.bind (h.pub_step hp hS hat hSg' rfl hA) fin2
  | sum cs =>
    obtain ⟨q, hq, -⟩ := h.sum_at rfl
    have hlt : ∀ i (hi : i < cs.length), cs[i].height < (Coord.sum cs).height := fun i hi =>
      height_lt (List.getElem_mem hi)
    refine Eventually.bind (h.sum_step hp hS rfl hq hA) fun st1 h1 => ?_
    rcases h1 with h1 | ⟨g1, hA1⟩
    · exact fin2 st1 (.inl h1)
    · exact Eventually.bind (h.loop hp hS rfl hq (fun i hi => hrec _ (hlt i hi))
        (fun i hi => by have := hlt i hi; unfold stk; omega) _ 0 g1 st1 rfl hA1) fin2

/-- **`push_terms` meets `SpecI` for every coordinate.** -/
theorem spec_all (hp : Placed pcode k) (hat : AddTermSpec rt (Sg + 32)) (hSg : Sg + 144 ≤ S) (c : Coord) :
    SpecI rt S c := by
  have key : ∀ n (c : Coord), c.height ≤ n → SpecI rt S c := by
    intro n
    induction n with
    | zero => exact fun c _ => spec_of hp hat hSg fun c' h' => absurd h' (by omega)
    | succ n ih => exact fun c hc => spec_of hp hat hSg fun c' h' => ih c' (by omega)
  exact key _ c le_rfl

/-- **`leaf::push_terms` meets its contract**, with `add_term` placed and `grow_one`'s contract for `Sg` bytes of
stack, `Sg + 144` bytes for `push_terms` at height `0`. -/
theorem push_terms_spec {ka : Nat} (hp : Placed ProverX64V3Clmul.Bus.LeafPushTerms.code k)
    (hpa : Placed ProverX64V3Clmul.Bus.LeafAddTerm.code ka) (hgrow : TermGrowOneSpec rt Sg) (hS : Sg + 144 ≤ S) :
    PushTermsSpec rt S := by
  intro σ c w pub ts kc tp cap inputs m0 hpre
  refine Eventually.mono (spec_all hp (add_term_spec hpa hgrow le_rfl) hS c σ w pub ts kc tp cap inputs m0 hpre)
    fun st h => h.imp_left fun ⟨e1, e2, σ', tp', cap', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      ⟨e1, e2, σ', tp', cap', h1, h2, h3, h4, h5, h6, h7, h8.imp_right And.right, h9⟩

end

end

#guard_axioms push_terms_spec

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
