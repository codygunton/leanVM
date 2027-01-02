module

public import ProverAsm.Bus.X64.Sort.QsU.Call
public import ProverAsm.Bus.X64.Sort.QsU.Small.Spec
public import ProverAsm.Bus.X64.Sort.HeapK.U
public import ProverAsm.Bus.X64.Sort.Median3K.U
public import ProverAsm.Heavy

/-!
# `quicksort<usize>`'s contract

- `loop`: from the loop's head, the function's end, by induction on the elements' count (ghost 21): after
  a partition the loop goes on with fewer.
- `spec`: `quicksort<usize>` meets `QuicksortSpec` for limits at most `L` with `B + 384 (L + 1)` bytes of stack, `B`
  its callees', by induction on the limit: the call on the left part is on a limit one less, `384` bytes lower.
- `quicksort_nostop`: with `heapsort<usize>` and `median3_rec<usize>` placed, given `memcpy`'s contract with `Sc` bytes,
  `Sc + 1408 + 384 (L + 1)` bytes of stack.
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverX64V3Clmul.Std.UsizeLt4

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}

/-- **The loop**: from the loop's head on fewer than `n` elements, the function's end. -/
theorem loop (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {S' : Nat} (hS' : S' + F ≤ S)
    {n1 : Nat} (hn1 : xs.length ≤ n1) (hheap : UnstableS NoStop heapsortUsizeLabel rt S UsizeAt 8 1 n1 Le)
    (hm3 : Median3S NoStop median3UsizeLabel rt S' UsizeAt 8)
    (hsm : ∀ g st, AtQ 8 F k S σ xs m0 sm (PSm rt S σ xs m0) g st →
      Eventually (step1 Host.exe) (DonePS NoStop UsizeAt 8 Le rt S σ xs m0) st)
    {L' : Nat} (hL' : L - 1 ≤ L') (hq : 0 < L → QuicksortS NoStop quicksortUsizeLabel rt S' UsizeAt 8 Le L') :
    ∀ (n : Nat) (g : Nat → BitVec 64) (st : MachineState), (g 21).toNat < n →
      AtQ 8 F k S σ xs m0 lp (PLp UsizeAt 8 Le rt S L σ xs m0) g st →
      Eventually (step1 Host.exe) (DonePS NoStop UsizeAt 8 Le rt S σ xs m0) st := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro g st hlt hA
    -- the loop's next turn: on fewer elements
    have next : ∀ (m : Nat) st', m ≤ (g 21).toNat → RNext k S L rt σ xs m0 m st' →
        Eventually (step1 Host.exe) (DonePS NoStop UsizeAt 8 Le rt S σ xs m0) st' := by
      rintro m st' hm (hd | ⟨g', hA', hlt'⟩)
      · exact .done _ hd
      · exact ih g' st' (by omega) hA'
    -- from a partition's start
    have part : ∀ st1, PsNext k S L rt σ xs m0 (g 21) st1 →
        Eventually (step1 Host.exe) (DonePS NoStop UsizeAt 8 Le rt S σ xs m0) st1 := by
      rintro st1 ⟨eq, g1, hA1, e1⟩
      refine (ps_step hp hpre hS hA1).bind fun st2 ⟨g2, hA2, e2⟩ => ?_
      refine (part_loop hp hpre hS (2 ^ 64 - (g2 31).toNat + 1) .t1 true g2 st2 (Nat.lt_succ_self _) hA2).bind
        fun st3 ⟨z, g3, hA3, e3⟩ => ?_
      have t3 : (g3 21).toNat = (g 21).toNat := by rw [e3, e2, e1]
      cases eq with
      | true => exact (bkE_step hp hpre hS hsm hA3).bind fun st4 h => next _ st4 (Nat.le_of_eq t3) h
      | false =>
        refine (bkL_step hp hpre hS hS' hL' hq hA3).bind fun st4 h => ?_
        rcases h with ⟨g4, hA4, hlt4⟩ | hstop
        · exact (rc_step hp hpre hS hsm hA4).bind fun st5 h => next _ st5 (by omega) h
        · exact .done _ (.inr hstop)
    -- from the pivot's choice
    have piv : ∀ st1, PivNext k S L rt σ xs m0 (g 21) st1 →
        Eventually (step1 Host.exe) (DonePS NoStop UsizeAt 8 Le rt S σ xs m0) st1 := by
      rintro st1 (⟨b, z, g1, hA1, e1⟩ | ⟨z, g1, hA1, e1⟩)
      · exact (an_step hp hpre hS hA1).bind fun st2 h => part st2 (e1 ▸ h)
      · exact (pz_step hp hpre hS hA1).bind fun st2 h => part st2 (e1 ▸ h)
    refine (lp_step hp hpre hS hS' hn1 hheap hm3 hA).bind fun st1 h => ?_
    rcases h with hd | ⟨g1, hA1, e1⟩ | hpv
    · exact .done _ hd
    · exact (m3_step hp hpre hS hA1).bind fun st2 h => piv st2 (e1 ▸ h)
    · exact piv st1 hpv

omit [Host] in
/-- The next limit's stack: `384` bytes lower. -/
theorem stk_succ {B Lm St : Nat} (hS : B + 384 * (Lm + 1 + 1) ≤ St) : B + 384 * (Lm + 1) ≤ St - 384 := by
  rw [Nat.mul_add_one 384 (Lm + 1)] at hS
  generalize 384 * (Lm + 1) = n at hS ⊢
  omega

omit [Host] in
/-- The stack's bounds: the callees' and the frame's below `St`, and the call's `St - 384` for a limit one less. -/
theorem stk {B Sc Lm St : Nat} (hSc : Sc + 384 ≤ B) (hS : B + 384 * (Lm + 1) ≤ St) :
    Sc + 384 ≤ St ∧ 384 ≤ St ∧ St - 384 + 384 ≤ St ∧ B ≤ St ∧ B ≤ St - 384 := by
  omega

/-- **A limit's step**: the contract for limits at most `Lm` with `St` bytes of stack, given it for `Lm - 1` with
`384` bytes less. -/
theorem spec_step (hp : Placed code k) (hl : Kraken.label! quicksortUsizeLabel = Host.addrOf k) {B Sc : Nat}
    (hcpy : MemcpySpec rt Sc) (hSc : Sc + F ≤ B)
    (hheap : ∀ S n1, B ≤ S → UnstableS NoStop heapsortUsizeLabel rt S UsizeAt 8 1 n1 Le)
    (hm3 : ∀ S, B ≤ S → Median3S NoStop median3UsizeLabel rt S UsizeAt 8) (Lm St : Nat)
    (hS : B + 384 * (Lm + 1) ≤ St)
    (hq : 0 < Lm → QuicksortS NoStop quicksortUsizeLabel rt (St - F) UsizeAt 8 Le (Lm - 1)) :
    QuicksortS NoStop quicksortUsizeLabel rt St UsizeAt 8 Le Lm := by
  intro σ0 ys d0 hqp
  obtain ⟨h1, h2, h3, h4, h5⟩ := stk hSc hS
  have hpre : Pre rt St Lm σ0 ys d0 := ⟨hqp, ElemsAt.mapped usizeAt_mapped (pre_parts hqp.1).2.1⟩
  have hsm := Small.small_net hp hcpy h1 σ0 ys d0 hpre
  rw [hl]
  refine (entry_step hp hpre h2 hsm).bind fun st h => ?_
  rcases h with hd | ⟨g, hA⟩
  · exact .done _ hd
  · exact loop hp hpre h2 (S' := St - F) h3 le_rfl (hheap St ys.length h4) (hm3 _ h5) hsm le_rfl hq _ g st
      (Nat.lt_succ_self _) hA

/-- **`quicksort<usize>` meets its contract without a stop** for limits at most `L` with `B + 384 (L + 1)` bytes of stack, given
`heapsort`'s and `median3_rec`'s with `B` and `memcpy`'s with `Sc`, `Sc + 384 ≤ B`: by induction on the limit. -/
theorem spec (hp : Placed code k) (hl : Kraken.label! quicksortUsizeLabel = Host.addrOf k) {B Sc : Nat}
    (hcpy : MemcpySpec rt Sc) (hSc : Sc + F ≤ B)
    (hheap : ∀ S n1, B ≤ S → UnstableS NoStop heapsortUsizeLabel rt S UsizeAt 8 1 n1 Le)
    (hm3 : ∀ S, B ≤ S → Median3S NoStop median3UsizeLabel rt S UsizeAt 8) :
    ∀ Lm St, B + 384 * (Lm + 1) ≤ St → QuicksortS NoStop quicksortUsizeLabel rt St UsizeAt 8 Le Lm := by
  intro Lm
  induction Lm with
  | zero => exact fun St hS => spec_step hp hl hcpy hSc hheap hm3 0 St hS fun h => absurd h (by omega)
  | succ Lm ih =>
    exact fun St hS => spec_step hp hl hcpy hSc hheap hm3 (Lm + 1) St hS fun _ =>
      ih (St - F) (stk_succ hS)

/-- **`quicksort<usize>` meets its contract without a stop** for limits at most `L` with `Sc + 1408 + 384 (L + 1)` bytes of stack,
placed at `k`, `heapsort<usize>` at `kH` and `median3_rec<usize>` at `kM`, given `memcpy`'s with `Sc`. -/
theorem quicksort_nostop (hp : Placed code k) {kH kM Sc : Nat} (hpH : Placed ProverX64V3Clmul.Std.UsizeLt3.code kH)
    (hpM : Placed ProverX64V3Clmul.Std.UsizeLt2.code kM) (hcpy : MemcpySpec rt Sc) (Lm St : Nat)
    (hS : Sc + 1408 + 384 * (Lm + 1) ≤ St) : QuicksortS NoStop quicksortUsizeLabel rt St UsizeAt 8 (· ≤ ·) Lm :=
  spec hp (hp.label (j := 0) rfl) hcpy (Nat.add_le_add_left (by decide) Sc)
    (fun _ _ h => HeapK.U.heapsort_nostop hpH (Nat.le_trans (by decide) (Nat.le_trans (Nat.le_add_left 1408 Sc) h)))
    (fun _ h => Median3K.U.median3_nostop hpM (Nat.le_trans (Nat.le_add_left 1408 Sc) h)) Lm St hS

end

#guard_axioms quicksort_nostop

end

end ProverAsm.Bus.X64.Sort.QsU
