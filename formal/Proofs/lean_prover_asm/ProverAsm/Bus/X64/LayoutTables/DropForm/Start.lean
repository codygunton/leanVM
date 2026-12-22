module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Entry

/-!
# `drop_glue::<Form>`: from the entry to the loop's head

An empty form: a taken front and a length of `0` (`entry_step`'s first leaf). A tree: the root word
read (`nz`), then the lazy root, its height and the entry count (`nz_step`). Either way the loop's
head with nothing handed out (`Pend` at `0`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.DyingNext (InBlocks RtI Keep Mem Front IterAt Hn count restBlocks
  nodeBlocks inRange_off inRange_nat usize_wrote load_usize frontAt_zero frontAt_congr restBlocks_zero
  c_zero)
open ProverX64V3Clmul.Verifier.LayoutFormForm

set_option Elab.async false

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h : Nat} {m0 : MachineData}

/-- At `nz`: nothing freed, RCX the root, the form's height and length words. -/
def PNz (rt : Runtime) (σ0 : RtState) (n : Node) (h : Nat) (m0 : MachineData) (d : MachineData) : Prop :=
  Mem rt σ0 m0 (formBlocks (some n)) [] d ∧ reg d .rcx = n.addr ∧
    UsizeAt d.dmem (off (reg m0 .rdi) 8) h ∧ UsizeAt d.dmem (off (reg m0 .rdi) 16) (count n)

/-- **From `nz`**: the lazy root, its height and the entry count, to the loop's head. -/
theorem nz_step (hp : Placed code k) {n : Node} (C : Ctx rt S σ0 (formBlocks (some n)) m0)
    (hN : NodeAt m0.dmem h none n) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ0 S m0 (formBlocks (some n))) Hn nz (fun _ d => PNz rt σ0 n h m0 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 128 (Out σ0 S m0 (formBlocks (some n))) Hn top
      (fact rt σ0 (some n) h m0 0) g' st') st := by
  obtain ⟨hM, hrcx, h8, h16⟩ := hA.p
  have r0 : (nz.envAt k g st.data).regions[0]? = some (base m0, 136) := frame0 hA (by decide)
  have hb2 : (nz.envAt k g st.data).regions[2]? = some (reg m0 .rdi, 24) := by
    show some (g 5, 24) = _
    rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  have lh : (nz.envAt k g st.data).load 2 8 8 = BitVec.ofNat 64 h :=
    load_usize (by rw [Env.base_eq hb2]; exact h8)
  have lc : (nz.envAt k g st.data).load 2 16 8 = BitVec.ofNat 64 (count n) :=
    load_usize (by rw [Env.base_eq hb2]; exact h16)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wNz ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, hA.next (B := top) hm hpc e_nz_top (fresh2_none (by decide))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ?_⟩, trivial⟩
  have hM' := mem_leaf C hA (by decide) hm (lim := [(0, 0, 128)]) (by heavy_decide) (by decide)
    (fun f hf => by cases hf) hM
  have w8 := usize_wrote (o := 8) (v := .lit 1) hm r0 (by decide) (by heavy_decide)
  have w16 := usize_wrote (o := 16) (v := .lit 0) hm r0 (by decide) (by heavy_decide)
  have w24 := usize_wrote (o := 24) (v := .reg .rcx) hm r0 (by decide) (by heavy_decide)
  have w32 := usize_wrote (o := 32) (v := .load 2 8 8) hm r0 (by decide) (by heavy_decide)
  have w72 := usize_wrote (o := 72) (v := .load 2 16 8) hm r0 (by decide) (by heavy_decide)
  rw [show (Sym.reg Reg64.rcx).eval (nz.envAt k g st.data) = n.addr from hrcx] at w24
  rw [show (Sym.load 2 8 8).eval (nz.envAt k g st.data) = _ from lh, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h8.1] at w32
  rw [show (Sym.load 2 16 8).eval (nz.envAt k g st.data) = _ from lc, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h16.1] at w72
  have hoff : ∀ o, off (itA m0) o = off (base m0) (8 + o) := fun o => addr_add _ _ _
  have hfr : FrontAt st'.data.dmem h none n 0 :=
    frontAt_congr n ((frontAt_zero n h none).mpr (shapeAt_of_nodeAt n h none hN)) fun b hb i hi => by
      have hb' : b ∈ formBlocks (some n) :=
        (blocks_perm n).symm.subset (List.mem_append_left _ (by rw [← restBlocks_zero]; exact hb))
      exact hM'.2.2 b hb' (by simp) i hi
  rw [fact0]
  refine ⟨0, [], Nat.zero_le _, hM', fun f hf => by cases hf, ?_, ?_⟩
  · simpa [frAt, Front.blocks, keysOf, restBlocks_zero, formBlocks] using (blocks_perm n).symm
  · show IterAt _ _ (.root n h)
    exact ⟨w8, by rw [hoff]; exact w16, by rw [hoff]; exact w24, by rw [hoff]; exact w32,
      by rw [hoff]; exact w72, hfr⟩

/-- **From the entry to the loop's head**, the form's root word `rootOf t`, a tree's height `h` and
its entry count in the form, its nodes in memory. -/
theorem entry_step (hp : Placed code k) {t : Option Node} (C : Ctx rt S σ0 (formBlocks t) m0)
    (hroot : UsizeAt m0.dmem (reg m0 .rdi) (rootOf t))
    (hsome : ∀ n, t = some n → UsizeAt m0.dmem (off (reg m0 .rdi) 8) h ∧
      UsizeAt m0.dmem (off (reg m0 .rdi) 16) (count n) ∧ NodeAt m0.dmem h none n) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn top
      (fact rt σ0 t h m0 0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hT := C.T; have htop := C.top; have h128 := C.S128
  have hbase := C.base_toNat
  have hF8 : Mapped m0.dmem (reg m0 .rdi) 8 := fun i hi => by
    rw [bytes_of_usizeAt hroot i hi]; rfl
  have hA := entry_at (k := k) C hF8
  have r0 : (entry.envAt k (g0 m0) m0).regions[0]? = some (base m0, 136) := by rw [entry_regions]; rfl
  have hb1 : (entry.envAt k (g0 m0) m0).base 1 = reg m0 .rdi := Env.base_eq (n := 8) (by rw [entry_regions]; rfl)
  have hrootL : (entry.envAt k (g0 m0) m0).load 1 0 8 = BitVec.ofNat 64 (rootOf t) :=
    load_usize (by rw [hb1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hroot)
  have hroot0 : ∀ n, t = some n → rootOf t ≠ 0 := fun n hn h0 => by
    subst hn
    obtain ⟨sz, hb⟩ := addr_mem n
    exact (C.blk _ hb).2.2.2.1 (BitVec.eq_of_toNat_eq (by simpa [rootOf] using h0))
  have hcond : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)).eval
      (entry.envAt k (g0 m0) m0) = b → decide (rootOf t = 0) = b := fun b hb => by
    rw [c_zero] at hb
    rw [← hb]
    show _ = decide (((entry.envAt k (g0 m0) m0).load 1 0 8).toNat = 0)
    rw [hrootL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hroot.1]
  refine At2.walk hp hA (cuts := cuts)
    (jt := jumpTable code) wEntry ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcs, hpc⟩ => ?_, fun st' ⟨hm, hcs, hpc⟩ => ?_, trivial⟩
  · -- an empty form
    have h0 : rootOf t = 0 := of_decide_eq_true (hcond _ hcs.1)
    have ht : t = none := by
      cases t with
      | none => rfl
      | some n => exact absurd h0 (hroot0 n rfl)
    subst ht
    have hM' := mem_leaf C hA (by decide) hm (lim := [(0, 0, 128)]) (by heavy_decide) (by decide)
      (fun f hf => by cases hf) (mem_entry C)
    have w8 := usize_wrote (o := 8) (v := .lit 0) hm r0 (by decide) (by heavy_decide)
    have w72 := usize_wrote (o := 72) (v := .lit 0) hm r0 (by decide) (by heavy_decide)
    refine .done _ ⟨_, hA.next (B := top) hm hpc e_entry_top (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ?_⟩
    rw [fact0]
    refine ⟨0, [], Nat.zero_le _, hM', fun f hf => by cases hf, by simp [frAt, Front.blocks, keysOf, formBlocks],
      w8, ?_⟩
    rw [show off (itA m0) 64 = off (base m0) 72 from addr_add _ _ _]
    exact w72
  · -- a tree: its root word
    have h0 : ¬rootOf t = 0 := of_decide_eq_false (hcond _ hcs.1)
    obtain ⟨n, rfl⟩ : ∃ n, t = some n := by
      cases t with
      | none => exact absurd rfl h0
      | some n => exact ⟨n, rfl⟩
    obtain ⟨h8, h16, hN⟩ := hsome n rfl
    have hww : writesWithin wEntry.S1 [(0, 0, 128)] = true := by heavy_decide
    have hso := hm.sameOutside_within hA.wf hww
    obtain ⟨hnwF, hapF, -, -⟩ := C.form
    have hform : ∀ j < 24, st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) =
        m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) := fun j hj => by
      refine hso _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_singleton] at hq
      subst hq
      rw [r0] at hb
      cases hb
      dsimp only at h1 h2
      rw [(form_byte C hj).2, hbase] at h1 h2
      unfold Apart at hapF
      rw [C.stk] at hapF
      omega
    have hm24 : Mapped m0.dmem (reg m0 .rdi) 24 := fun j hj => by
      rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ 16 ≤ j) with hj' | hj' | hj'
      · rw [bytes_of_usizeAt hroot j hj']; rfl
      · have := bytes_of_usizeAt h8 (j - 8) (by omega)
        rw [off, addr_add, show 8 + (j - 8) = j by omega] at this
        rw [this]; rfl
      · have := bytes_of_usizeAt h16 (j - 16) (by omega)
        rw [off, addr_add, show 16 + (j - 16) = j by omega] at this
        rw [this]; rfl
    have hkeep : ∀ {o v}, o + 8 ≤ 24 → UsizeAt m0.dmem (off (reg m0 .rdi) o) v →
        UsizeAt st'.data.dmem (off (reg m0 .rdi) o) v := fun ho hv =>
      UsizeAt.of_eq hv fun j hj => by rw [off, addr_add]; exact hform _ (by omega)
    have hrcx : reg st'.data .rcx = n.addr := by
      rw [show reg st'.data .rcx = _ from hm.regs .rcx _
        (show wEntry.S1.reg .rcx = some (.load 1 0 8) by decide +kernel)]
      show (entry.envAt k (g0 m0) m0).load 1 0 8 = _
      rw [hrootL]
      exact BitVec.ofNat_toNat _ |>.trans (BitVec.setWidth_eq _)
    have hM' := mem_leaf C hA (by decide) hm hww (by decide) (fun f hf => by cases hf) (mem_entry C)
    have hg5 : gOf [] (entry.envAt k (g0 m0) m0) 5 = reg m0 .rdi := by
      show g0 m0 5 = _
      rw [g0, entryG_low (by decide)]
      exact fixedG_reg m0 128 .rdi
    have hAz : At2 k m0 128 (Out σ0 S m0 (formBlocks (some n))) Hn nz (fun _ d => PNz rt σ0 n h m0 d)
        (gOf [] (entry.envAt k (g0 m0) m0)) st' := by
      refine hA.next (B := nz) hm hpc e_entry_nz (fun r hr b nb hb => ?_) (fun q hq => by cases hq)
        (fun q hq => by cases hq)
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
        ⟨hM', hrcx, hkeep (by omega) h8, hkeep (by omega) h16⟩
      have hr2 : r = 2 := by
        have := (Cut.regions_get nz.toCut _ r).symm.trans hb
        rcases Nat.lt_or_ge r 3 with h' | h'
        · omega
        · rw [List.getElem?_eq_none (by simp [nz, mk, rs0]; omega)] at this; cases this
      subst hr2
      rw [show (nz.regions (gOf [] (entry.envAt k (g0 m0) m0)))[2]? =
        some (gOf [] (entry.envAt k (g0 m0) m0) 5, 24) from rfl, hg5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨fun j hj => by rw [hform j hj]; exact hm24 j hj, hnwF, fun r2 b2 n2 hne hb2 hro => ?_,
        fun _ j hj => (form_byte C hj).1, fun h' => absurd h' (by simp [nz, mk])⟩
      have hr2 : r2 < 2 := by
        have := (Cut.regions_get nz.toCut _ r2).symm.trans hb2
        rcases Nat.lt_or_ge r2 3 with h' | h'
        · omega
        · rw [List.getElem?_eq_none (by simp [nz, mk, rs0]; omega)] at this; cases this
      match r2, hr2 with
      | 0, _ =>
        have h17 : gOf [] (entry.envAt k (g0 m0) m0) 17 = base m0 := g0_17
        rw [show (nz.regions (gOf [] (entry.envAt k (g0 m0) m0)))[0]? =
          some (gOf [] (entry.envAt k (g0 m0) m0) 17, 136) from rfl, h17, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        unfold Apart at hapF ⊢
        rw [C.stk] at hapF
        rw [hbase]
        omega
      | 1, _ =>
        exact absurd hro (by simp [nz, mk])
    exact nz_step hp C hN hAz

end

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
