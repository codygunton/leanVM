module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Push

/-!
# `leaf::add_term`: `push` and `grown`

`push_step`: room in the `Vec`, to `slot`; else `grow_one` (`TermGrowOneSpec`), which stops or returns
to `grown`, the buffer grown (`grow_buf`). `grown_step`: to `slot`.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.RawVec ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (eq64 add64 sub64 load_usize df_leaf)
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option Elab.async false

@[expose] public section

theorem ww_of_call [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut2} {p : Nat} {Sy : SState} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A B p Sy lim clim cp = true) : writesWithin Sy lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h; exact h.1.1.1.1.2

/-- A byte of copied bytes that were data memory. -/
theorem get_of_bytesOf {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : BytesAt d' a' (NativeRustcX64.bytesOf d a n)) (hm : Mapped d a n) {i : Nat} (hi : i < n) :
    d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := by
  rw [h i (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; exact hi)]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  have := hm i hi
  cases h0 : d.get? (a + BitVec.ofNat 64 i) with
  | none => rw [h0] at this; cases this
  | some v => rfl

/-- `Handed` in a later memory. -/
theorem Handed.kept {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m m1 m2 : MachineData} {p : BitVec 64}
    {n : Nat} (h : Handed S σ σ' G m m1 p n) (hk : Kept m1.dmem m2.dmem) : Handed S σ σ' G m m2 p n :=
  ⟨h.1.of_kept hk, h.2.1, h.2.2⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- A byte of the frame, the `Vec` or the term is not on a callee's stack below the frame. -/
theorem regs_not_callee (hpre : AddTermPre rt S σ0 ts t tp cap m0) {Sg : Nat} (hSg : Sg + 32 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 32) {a : BitVec 64}
    (ha : InRange (rspOf m0 - BitVec.ofNat 64 32) 40 a ∨ InRange (reg m0 .rdi) 24 a ∨ InRange (reg m0 .rsi) 48 a) :
    ¬scratch d Sg a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  obtain ⟨⟨⟨hnR, apR⟩, -, -⟩, ⟨⟨hnS, apS⟩, -, -⟩, -⟩ := pre_regions hpre
  unfold NoWrap at hnR hnS
  unfold Apart at apR apS
  rw [toNat_sub_ofNat hS0] at apR apS
  intro hs
  unfold scratch at hs
  rw [hd, inRange_iff (by rw [toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega),
    toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega),
    toNat_sub_ofNat (by omega)] at hs
  rcases ha with ha | ha | ha
  · rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at ha; omega
  · rw [inRange_iff hnR] at ha; omega
  · rw [inRange_iff hnS] at ha; omega

/-- The `Vec`'s and the term's bytes as `Own0`, by range. -/
theorem own0_of_range (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {a : BitVec 64}
    (ha : InRange (reg m0 .rdi) 24 a ∨ InRange (reg m0 .rsi) 48 a) : Own0 σ0 m0 tp cap a := by
  obtain ⟨-, oV, oT⟩ := regs_own0 hS hpre
  obtain ⟨⟨⟨hnR, -⟩, -, -⟩, ⟨⟨hnS, -⟩, -, -⟩, -⟩ := pre_regions hpre
  rcases ha with ha | ha
  · obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hnR).mp ha).1 ((inRange_iff hnR).mp ha).2
    exact oV i hi
  · obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hnS).mp ha).1 ((inRange_iff hnS).mp ha).2
    exact oT i hi

/-- The term at a memory that agrees with the entry's on it. -/
theorem term_keep (hpre : AddTermPre rt S σ0 ts t tp cap m0) {d : DataMem} {R : BitVec 64 → Prop}
    (hd : SameOutside m0.dmem d R) (hR : ∀ i < 48, ¬R (reg m0 .rsi + BitVec.ofNat 64 i)) :
    TermAt d (reg m0 .rsi) t :=
  TermAt.move (a := reg m0 .rsi) hpre.2.2.2.2.2.1 fun i hi => hd _ (hR i hi)

/-- A term byte is not in the frame. -/
theorem term_not_frame (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {i : Nat} (hi : i < 48) :
    ¬InRange (rspOf m0 - BitVec.ofNat 64 32) 40 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  obtain ⟨-, ⟨⟨hnS, apS⟩, -, -⟩, -⟩ := pre_regions hpre
  unfold NoWrap at hnS
  unfold Apart at apS
  rw [toNat_sub_ofNat hS0] at apS
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- The `Vec`'s words at the entry, at offset `o`, with `0` as `off _ 0`. -/
theorem w0_off (hpre : AddTermPre rt S σ0 ts t tp cap m0) : UsizeAt m0.dmem (off (reg m0 .rdi) 0) cap := by
  rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact (pre_vec hpre).1

omit [Host] in
/-- **`BufOk` across writes that keep data memory**, none on the `Vec`'s first 16 bytes or the elements. -/
theorem BufOk.keep {σ : RtState} {d d' : MachineData} {tp' : BitVec 64} {cap' : Nat}
    (h : BufOk σ0 m0 ts tp cap S σ d tp' cap') {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hv : ∀ i < 16, ¬R (reg m0 .rdi + BitVec.ofNat 64 i))
    (he : ∀ i < ts.size, ∀ b < 48, ¬R (tp' + BitVec.ofNat 64 (48 * i + b))) :
    BufOk σ0 m0 ts tp cap S σ d' tp' cap' := by
  obtain ⟨h1, h2, h3, h4, h5, hc, hp, hel, hl, hh⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ProverAsm.Bus.X64.UsizeAt.of_eq hc fun i hi => hs _ (hv i (by omega)),
    ProverAsm.Bus.X64.UsizeAt.of_eq hp fun i hi => hs _ (by rw [off, addr_add]; exact hv _ (by omega)),
    fun i hi => TermAt.move (hel i hi) fun b hb => hs _ (by rw [off, addr_add]; exact he i hi b hb), hl,
    hh.imp id fun hh => Handed.kept hh hk⟩

/-! ## The push -/

/-- At `push`, the `Vec`'s words, the term and the runtime after a leaf that writes in the frame. -/
theorem push_leaf (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : AtA k m0 σ0 S tp cap push (PPush rt σ0 m0 ts t tp cap) g st) {Sy : SState}
    (hm : Match (push.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 32)) = true) :
    Same0 m0 st'.data ∧ RtIn rt σ0 m0 (Xb tp cap) σ0 st'.data ∧ TermAt st'.data.dmem (reg m0 .rsi) t ∧
      UsizeAt st'.data.dmem (reg m0 .rdi) cap ∧ UsizeAt st'.data.dmem (off (reg m0 .rdi) 8) tp.toNat ∧
      ∀ i (hi : i < ts.size), TermAt st'.data.dmem (off tp (48 * i)) ts[i] := by
  obtain ⟨⟨-, hσ, h0, -, -⟩, -⟩ := hA.p
  have h0' := same0_leaf hS hpre hA rfl hm hw hl h0
  obtain ⟨w0, w8, -, -⟩ := pre_vec hpre
  refine ⟨h0', rtIn_frame hS hpre hA rfl hm hw hl hσ, term_keep hpre h0' fun i hi => term_not_frame hS hpre hi,
    ?_, vec_at hS hpre h0' w8 (by omega), fun i hi => elt_at hS hpre h0' hi⟩
  have := vec_at hS hpre h0' (w0_off hpre) (by omega)
  rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **`grow_one`'s precondition** at the call from `push`. -/
theorem grow_pre (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {Sg : Nat} (hSg : Sg + 32 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 32) (hk : Kept m0.dmem d.dmem)
    (hdf : d.df = false) (hσ : RtIn rt σ0 m0 (Xb tp cap) σ0 d) (hrdi : reg d .rdi = reg m0 .rdi)
    (hc : UsizeAt d.dmem (reg m0 .rdi) cap) (hp : UsizeAt d.dmem (off (reg m0 .rdi) 8) tp.toNat) :
    GrowOnePreFor 48 rt Sg σ0 ⟨BitVec.ofNat 64 cap, tp⟩ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  obtain ⟨-, -, -, hle, hc63, -, -⟩ := pre_vec hpre
  have h63 := (len_bound hpre).2
  obtain ⟨⟨⟨hnR, apR⟩, -, hgR⟩, -, ⟨⟨hnB, apB⟩, -, -⟩, -, apRB, -⟩ := pre_regions hpre
  have hcn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hblk : (⟨BitVec.ofNat 64 cap, tp⟩ : VecHdr).block 48 = if cap = 0 then [] else [(tp, 48 * cap)] := by
    unfold VecHdr.block
    simp only [hcn]
    by_cases h0 : cap = 0
    · subst h0; rfl
    · rw [ite_eq_right (show BitVec.ofNat 64 cap ≠ 0 from fun h => h0 (by rw [← hcn, h]; rfl)), ite_eq_right h0]
  unfold NoWrap at hnR hnB
  unfold Apart at apR apB apRB
  rw [toNat_sub_ofNat hS0] at apR apB
  have hst : (rspOf d - BitVec.ofNat 64 Sg).toNat = (rspOf m0).toNat - 32 - Sg := by
    rw [hd, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  refine ⟨hdf, callee_rtPre hpre.2.1 (buf_off hpre) hSg hd hk hσ, ⟨?_, ?_⟩, by rw [hcn]; omega, ?_, ⟨?_, ?_⟩,
    ?_, ?_⟩
  · rw [hrdi, hcn]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt hc
  · rw [hrdi]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt hp
  · rw [hblk]
    split
    · intro b hb; cases hb
    · rename_i h0
      obtain ⟨hl, hm, hnw, -⟩ := pre_buf hpre (by omega)
      intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hl, hm.of_kept hk, hnw⟩
  · intro x hx
    rw [hblk] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · show (reg d .rdi).toNat + 16 ≤ 2 ^ 64; rw [hrdi]; omega
    · show (rspOf d - BitVec.ofNat 64 Sg).toNat + (Sg + 8) ≤ 2 ^ 64; rw [hst]; omega
    · split at hx
      · cases hx
      · rw [List.mem_singleton] at hx; subst hx; exact hnB
  · rw [hblk]
    refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun y hy => ?_) ?_)
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · show (reg d .rdi).toNat + 16 ≤ (rspOf d - BitVec.ofNat 64 Sg).toNat ∨
          (rspOf d - BitVec.ofNat 64 Sg).toNat + (Sg + 8) ≤ (reg d .rdi).toNat
        rw [hst, hrdi]; omega
      · split at hy
        · cases hy
        · rw [List.mem_singleton] at hy; subst hy
          show (reg d .rdi).toNat + 16 ≤ tp.toNat ∨ tp.toNat + 48 * cap ≤ (reg d .rdi).toNat
          rw [hrdi]; omega
    · split at hy
      · cases hy
      · rw [List.mem_singleton] at hy; subst hy
        show (rspOf d - BitVec.ofNat 64 Sg).toNat + (Sg + 8) ≤ tp.toNat ∨
          tp.toNat + 48 * cap ≤ (rspOf d - BitVec.ofNat 64 Sg).toNat
        rw [hst]; omega
    · split
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
  · rintro p ⟨r, hr, hin⟩
    rw [List.mem_singleton] at hr
    subst hr
    rw [hrdi] at hin
    exact vec_notOwned hpre p ⟨_, List.mem_singleton_self _, by
      show (p - reg m0 .rdi).toNat < 24; unfold InRange at hin; dsimp only at hin; omega⟩
  · intro l hl i hi hin
    rw [hrdi] at hin
    exact hgR l hl i hi (by
      show (gotAddr l + BitVec.ofNat 64 i - reg m0 .rdi).toNat < 24; unfold InRange at hin; omega)

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
