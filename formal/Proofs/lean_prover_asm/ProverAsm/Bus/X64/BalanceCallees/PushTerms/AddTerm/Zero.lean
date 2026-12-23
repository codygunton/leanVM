module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Exits

/-!
# `leaf::add_term`: the removal of a zero sum

`zl_step`: the last element moved over element `j`, the length one less (`addTerm_swap`). `ze_step`:
element `j`, the last, dropped (`addTerm_pop`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)
open ProverAsm.Bus.X64.Coarsen (eq64 add64 sub64 load_usize df_leaf usize_leaf)
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- The memory of a removal's return, as ranges of numbers: the frame, element `j`, the `Vec`'s length. -/
def ZeroR (m0 : MachineData) (tp : BitVec 64) (j : Nat) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 32) 40 a ∨ (tp.toNat + 48 * j ≤ a.toNat ∧ a.toNat < tp.toNat + 48 * j + 48) ∨
    ((reg m0 .rdi).toNat + 16 ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 24)

/-- **A removal's return**: the memory as the entry's but for `ZeroR`, and the length. -/
theorem zero_mem (hpre : AddTermPre rt S σ0 ts t tp cap m0) {j : Nat} (hj : j < ts.size) {d d' : DataMem}
    (hso : SameOutside d d' (fun a => ((tp.toNat + 48 * j ≤ a.toNat ∧ a.toNat < tp.toNat + 48 * j + 48) ∨
      ((reg m0 .rdi).toNat + 16 ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 24))))
    (hcoef : SameOutside m0.dmem d (fun a => InRange (rspOf m0 - BitVec.ofNat 64 32) 40 a ∨
      InRange (tp + BitVec.ofNat 64 (48 * j + 24)) 24 a)) :
    SameOutside m0.dmem d' (ZeroR m0 tp j) := by
  obtain ⟨hle, h63⟩ := len_bound hpre
  obtain ⟨-, -, hnwB, -, hend⟩ := pre_buf hpre (by omega)
  have ht := elt_toNat hpre (n := 48 * j + 24) (by omega)
  refine (hcoef.trans hso).mono fun a h => ?_
  rcases h with (h | h) | h
  · exact .inl h
  · rw [inRange_iff (by rw [ht]; omega), ht] at h
    exact .inr (.inl ⟨by omega, by omega⟩)
  · exact .inr h

/-- An element other than `j` misses `ZeroR`. -/
theorem elt_not_zeroR (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {i j : Nat} (hi : i < ts.size)
    (hij : i ≠ j) {b : Nat} (hb : b < 48) : ¬ZeroR m0 tp j (tp + BitVec.ofNat 64 (48 * i + b)) := by
  obtain ⟨hle, h63⟩ := len_bound hpre
  have ht := elt_toNat hpre (n := 48 * i + b) (by omega)
  rintro (h | h | h)
  · exact buf_not_frame hS hpre (by omega) h
  · rw [ht] at h; rcases Nat.lt_or_gt_of_ne hij with h' | h' <;> omega
  · rw [ht] at h
    exact (vec_toNat hS hpre (i := (tp.toNat + (48 * i + b)) - (reg m0 .rdi).toNat) (by omega)).2.2
      (48 * i + b) (by omega) (by omega)

/-- The `Vec`'s first 16 bytes miss `ZeroR`. -/
theorem vec_not_zeroR (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {j : Nat} (hj : j < ts.size)
    {o : Nat} (ho : o < 16) : ¬ZeroR m0 tp j (reg m0 .rdi + BitVec.ofNat 64 o) := by
  obtain ⟨hle, h63⟩ := len_bound hpre
  obtain ⟨ht, hf, hb⟩ := vec_toNat hS hpre (i := o) (by omega)
  rintro (h | h | h)
  · exact hf h
  · rw [ht] at h; exact hb (48 * j + ((reg m0 .rdi).toNat + o - tp.toNat - 48 * j)) (by omega) (by omega)
  · rw [ht] at h; omega

/-- The `Vec`'s capacity and buffer at a removal's return, and its length `n`. -/
theorem zero_vec (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {j : Nat} (hj : j < ts.size)
    {d : DataMem} (hd : SameOutside m0.dmem d (ZeroR m0 tp j)) {n : Nat} (hn : n ≤ ts.size)
    (hl : UsizeAt d (off (reg m0 .rdi) 16) n) {ts' : Array Term} (hsz : ts'.size = n)
    (he : ∀ i (hi : i < ts'.size), TermAt d (off tp (48 * i)) ts'[i]) :
    UsizeAt d (reg m0 .rdi) cap ∧ TermsAt d (reg m0 .rdi) tp ts' := by
  obtain ⟨w0, w8, -, hle, hc63, hp0, hp8⟩ := pre_vec hpre
  have hc : UsizeAt d (reg m0 .rdi) cap := ProverAsm.Bus.X64.UsizeAt.of_eq w0 fun i hi => hd _ (by
    have := vec_not_zeroR hS hpre hj (o := 0 + i) (by omega); rwa [Nat.zero_add] at this)
  refine ⟨hc, termsAt_of hc (usize_keep hd w8 fun i hi => vec_not_zeroR hS hpre hj (by omega))
    (by rw [hsz]; exact hl) (by omega) hc63 hp0 hp8 he⟩

/-- The length one less, as the code writes it. -/
theorem len_sub1 {env : Env} (h19 : env.vars 19 = BitVec.ofNat 64 ts.size) (hn : 0 < ts.size)
    (h64 : ts.size < 2 ^ 64) :
    ((Sym.bin .sub .W64 (.var 19) (.lit 1)).eval env).toNat = ts.size - 1 := by
  show (BinOp.apply .sub .W64 (env.vars 19) (BitVec.ofNat 64 1)).toNat = _
  rw [sub64, h19, sub1_ofNat hn h64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **At `zl`**: the last element moved over element `j`, the return. -/
theorem zl_step (hp : Placed code k) (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k m0 σ0 S tp cap zl (PZl rt σ0 m0 ts t tp cap) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 ts t tp cap m0) st := by
  obtain ⟨hle, h63⟩ := len_bound hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wZl ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hw := ww_of_exit zl_exit
  obtain ⟨j, hj, heq, hn, hc0, ⟨hj1, e33⟩, hb1, hb3, e19, hσ', hdf', hso, hcoef⟩ := zero_exit hpre rfl hA hm hw
  obtain ⟨e1, e2, hpost⟩ := exit_post hS hpre hA rfl hm hpc zl_exit (by decide) hσ'
  obtain ⟨hlive, -, -, -, -⟩ := pre_buf hpre (by omega)
  have hb4 : (zl.envAt k g st.data).regions[4]? = some (tp + BitVec.ofNat 64 (48 * (ts.size - 1)), 48) := by
    rw [← e33]; rfl
  have hd := zero_mem hpre hj hso hcoef
  obtain ⟨hsz, hel⟩ := addTerm_swap hj1 heq hn hc0
  have hl := usize_leaf hm hb1 (off := 16) (by decide) zl_w.2
  rw [len_sub1 (env := zl.envAt k g st.data) e19 (by omega) (by omega)] at hl
  obtain ⟨hc, hT⟩ := zero_vec hS hpre hj hd (n := ts.size - 1) (by omega) hl hsz fun i hi => by
    obtain ⟨hi', he⟩ := hel i (by omega)
    rw [he]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hlast : TermAt st.data.dmem (off tp (48 * (ts.size - 1))) ts[ts.size - 1] :=
        elt_keep hpre hcoef (by omega) fun b hb h => by
          have hn' := elt_not_zeroR (j := i) hS hpre (i := ts.size - 1) (by omega) (by omega) hb
          refine hn' ?_
          rcases h with h | h
          · exact .inl h
          · obtain ⟨-, -, hnwB, -, hend⟩ := pre_buf hpre (by omega)
            have ht := elt_toNat hpre (n := 48 * i + 24) (by omega)
            have ht' := elt_toNat hpre (n := 48 * (ts.size - 1) + b) (by omega)
            rw [inRange_iff (by rw [ht]; omega), ht, ht'] at h
            exact .inr (.inl ⟨by rw [ht']; omega, by rw [ht']; omega⟩)
      refine TermAt.move hlast fun b hb => ?_
      rw [off, off, copy48 hm hA.wf hb3 hb4 le_rfl zl_w.1 b hb]
      rfl
    · rw [ite_eq_right hij]
      exact elt_keep hpre hd (by omega) fun b hb => elt_not_zeroR hS hpre (by omega) hij hb
  exact .done _ ⟨e1, e2, σ0, tp, cap, hpost, hdf', fun b hb _ => hb, vec_notOwned hpre, hT, hc, .inr hlive,
    .inl rfl⟩

/-- **At `ze`**: element `j`, the last, dropped, the return. -/
theorem ze_step (hp : Placed code k) (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k m0 σ0 S tp cap ze (PZe rt σ0 m0 ts t tp cap) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 ts t tp cap m0) st := by
  obtain ⟨hle, h63⟩ := len_bound hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wZe ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hw := ww_of_exit ze_exit
  obtain ⟨j, hj, heq, hn, hc0, hjl, hb1, -, e19, hσ', hdf', hso, hcoef⟩ := zero_exit hpre rfl hA hm hw
  obtain ⟨e1, e2, hpost⟩ := exit_post hS hpre hA rfl hm hpc ze_exit (by decide) hσ'
  obtain ⟨hlive, -, -, -, -⟩ := pre_buf hpre (by omega)
  have hd := zero_mem hpre hj hso hcoef
  obtain ⟨hsz, hel⟩ := addTerm_pop hjl heq hn hc0
  have hl := usize_leaf hm hb1 (off := 16) (by decide) ze_w
  rw [len_sub1 (env := ze.envAt k g st.data) e19 (by omega) (by omega)] at hl
  obtain ⟨hc, hT⟩ := zero_vec hS hpre hj hd (n := ts.size - 1) (by omega) hl hsz fun i hi => by
    obtain ⟨hi', he⟩ := hel i (by omega)
    rw [he]
    exact elt_keep hpre hd (by omega) fun b hb => elt_not_zeroR hS hpre (by omega) (by omega) hb
  exact .done _ ⟨e1, e2, σ0, tp, cap, hpost, hdf', fun b hb _ => hb, vec_notOwned hpre, hT, hc, .inr hlive,
    .inl rfl⟩

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
