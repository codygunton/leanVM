module

public import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Bus.X64.Products.Kit.RustHeap
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Runtime.X64.GotSlots
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A new block, and a closure that writes a held one

`Path.alloc`: a block from Rust's allocator. `Path.out`: a closure whose outputs are places of the frame and parts of one block of the stretch. `out_pre`: what such a closure asks of its entry (`TaskPre`, `TaskData`).
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **An output of the closure**: a place of the frame, in one of the ranges `L`, or a part of the block `c`. -/
def OutIn (m0 : MachineData) (L : List (Nat × Nat)) (c : BitVec 64 × Nat) (r : BitVec 64 × Nat) : Prop :=
  (∃ o, r.1 = gf m0 o ∧ 0 < r.2 ∧ o + r.2 ≤ 3072 ∧ (o, o + r.2) ∈ L) ∨ ∃ i, r.1 = off c.1 i ∧ i + r.2 ≤ c.2

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {ps : BitVec 64} {t : PsArgs} {L L1 : List (Nat × Nat)} {hold own : List (BitVec 64 × Nat)} {h0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr}
  {sp : Sponge} {bytes : List UInt8} {s0 st : MachineState} {R : MachineState → Prop} {c : BitVec 64 × Nat} {outs : List (BitVec 64 × Nat)}

local notation "Path'" => Path rt S σ T pool wp tb cell sc blocks W m0 ps t
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

/-- An address of an output is in the frame or in the block. -/
theorem out_cases (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines own m) (hc : c ∈ own) (hO : ∀ r ∈ outs, OutIn m0 L1 c r) {q : BitVec 64} (hq : InRegions outs q) :
    (∃ i < 3072, q = gf m0 i ∧ ∃ r ∈ L1, r.1 ≤ i ∧ i < r.2) ∨ InRange c.1 c.2 q := by
  obtain ⟨r, hr, hq⟩ := hq
  rcases hO r hr with ⟨o, e, -, h1, h2⟩ | ⟨i, e, h1⟩
  · rw [e] at hq
    obtain ⟨i, hi, e1, h3, h4⟩ := gf_in hq h1
    exact .inl ⟨i, hi, e1, _, h2, h3, h4⟩
  · rw [e] at hq
    have h5 := (own_live h hc).2.2.2.2.2
    have h3 : (q - off c.1 i).toNat < r.2 := hq
    have e2 : q = c.1 + BitVec.ofNat 64 (i + (q - off c.1 i).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    exact .inr (by rw [e2]; exact inRange_lt' (by omega))

/-- **The entry of a closure** that reads `TaskIn` and writes `outs`. -/
theorem out_pre (H : Home') (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines own m) (hSr : Sr + 3184 ≤ S) (Rt : RoAt S σ T pool wp tb cell sc blocks rw m0 (tableRegions productsRodata))
    (hT : TablesAt m0 S productsRodata) {F : List (Nat × Nat)} (hc : c ∈ own) (hn : c ∉ hold) (hhold : ∀ b ∈ hold, b ∈ own) (hO : ∀ r ∈ outs, OutIn m0 L1 c r) (hp : outs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (hF : ∀ r ∈ F, r.1 + r.2 ≤ 3072 ∧ ∀ l ∈ L1, r.1 + r.2 ≤ l.1 ∨ l.2 ≤ r.1) {Pr : DataMem → Prop} (hP : Reads (TaskIn m0 hold F) Pr m.dmem) (hrt : RtPre rt Sr σ' m) (hcr : CallRule m) :
    TaskPre Sr (TaskIn m0 hold F) Pr outs m ∧ TaskData rt Sr outs m := by
  have hst := stack_wrap H h.rsp hSr
  have hd := H.depth
  have lc := own_live h hc
  have up : ∀ q, scratchRet m Sr q → scratchRet m0 S q := fun q hq ↦ stk_ret H (h.callee_ret H (by omega) (by omega) hq)
  have sym : ["memcpy", "memset"].Sublist runtimeSyms := by decide +kernel
  -- Each output lies in a range that is not empty and is apart from the rest.
  have big : ∀ r ∈ outs, ∃ b : BitVec 64 × Nat, ∃ i, r.1 = off b.1 i ∧ i + r.2 ≤ b.2 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 ∧ (∀ q, InRange b.1 b.2 q → (m.dmem.get? q).isSome ∧ ¬ scratchRet m Sr q ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i) := fun r hr ↦ by
    rcases hO r hr with ⟨o, e, h1, h2, -⟩ | ⟨i, e, h1⟩
    · refine ⟨r, 0, by rw [off, BitVec.add_zero], by omega, h1, ?_, fun q hq ↦ ?_⟩
      · have a1 := H.gf_nat (o := o) (by omega)
        have a2 := H.rsp
        rw [e]; omega
      · rw [e] at hq
        obtain ⟨i, hi, rfl, -⟩ := gf_in hq h2
        have h3 := gf_slot H hi
        exact ⟨h.stk_map H h3, gf_ret H h.rsp hSr hi, fun l hl i hi hx ↦ H.rt.2.2.2.2.2 l hl i hi (hx ▸ h3)⟩
    · exact ⟨c, i, e, h1, lc.2.2.2.2.1, lc.2.2.2.2.2, fun q hq ↦ ⟨mapped_in lc.1 hq, fun hx ↦ h.own_stk H hc hq (up q hx), fun l hl i hi hx ↦ h.run.1.2.2.2.1 _ (h.own.live _ hc) l hl i hi (hx ▸ hq)⟩⟩
  have part : ∀ {b : BitVec 64 × Nat} {i n : Nat} {a : BitVec 64} {k : Nat}, i + n ≤ b.2 → b.1.toNat + b.2 < 2 ^ 64 → Apart b.1 b.2 a k → Apart (off b.1 i) n a k := fun {b i n a k} h1 h2 h3 ↦ by
    have : (off b.1 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by omega)
    unfold Apart at h3 ⊢
    omega
  have wr : ∀ r ∈ outs, NoWrap r.1 r.2 := fun r hr ↦ by
    obtain ⟨b, i, e, h1, -, h2, -⟩ := big r hr
    have : (off b.1 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by omega)
    unfold NoWrap
    rw [e, this]; omega
  have sub : ∀ r ∈ outs, ∀ q, InRange r.1 r.2 q → (m.dmem.get? q).isSome ∧ ¬ scratchRet m Sr q := fun r hr q hq ↦ by
    obtain ⟨b, i, e, h1, -, h2, h3⟩ := big r hr
    have h4 : (off b.1 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by omega)
    have h5 := (inRange_iff (wr r hr)).mp hq
    rw [e, h4] at h5
    have := h3 q ((inRange_iff (by omega)).mpr (by omega))
    exact ⟨this.1, this.2.1⟩
  have got := fun l (hl : l ∈ ["memcpy", "memset"]) ↦ (hrt.gotAt (areas := []) sym fun _ hx ↦ by cases hx).1.1 l hl
  refine ⟨⟨hcr.2, hrt.1, hcr.1, ⟨Rt.tablesAt H h (by omega) (by omega) hT, fun q hq hq' ↦ ?_⟩, ⟨fun l hl ↦ ?_, (hrt.gotAt (areas := []) sym fun _ hx ↦ by cases hx).1.2⟩, hP, fun r hr ↦ ?_, hp, fun q hq ↦ ?_⟩, hcr,
    Runtime.DataOk.of_inv hrt.2.1 fun q hq hx ↦ ?_⟩
  · rcases out_cases h hc hO hq' with ⟨i, hi, rfl, -⟩ | hx
    · exact (Rt.now H h hq).2.2.2.2.2 (gf_slot H hi)
    · exact ro_own h Rt hc hq hx
  · obtain ⟨b1, b2, b3, -⟩ := got l hl
    refine ⟨b1, b2, b3, fun r hr ↦ ?_⟩
    obtain ⟨b, i, e, h1, h0, h2, h3⟩ := big r hr
    have h4 : Apart b.1 b.2 (gotAddr l) 8 := Fragment.apart_of_disjoint h0 (by decide) (by unfold NoWrap; omega) b2 fun q hq hq' ↦ (h3 q hq).2.2 l (sym.subset hl) _ hq' (by rw [eq_add_off])
    have h5 := part h1 h2 h4
    rw [← e] at h5
    unfold Apart at h5 ⊢; omega
  · obtain ⟨b, i, e, h1, h0, h2, h3⟩ := big r hr
    refine ⟨fun i hi ↦ (sub r hr _ (inRange_lt' hi)).1, wr r hr, ?_⟩
    rw [e]
    exact part h1 h2 (Fragment.apart_of_disjoint h0 (by omega) (by unfold NoWrap; omega) hst fun q h5 h6 ↦ (h3 q h5).2.1 h6)
  · rcases hq with ⟨b, hb, hq⟩ | ⟨r, hr, hq⟩
    · have hx := h.own_stk H (hhold b hb) hq
      refine ⟨fun hy ↦ hx (up q hy), fun hy ↦ ?_⟩
      rcases out_cases h hc hO hy with ⟨i, hi, rfl, -⟩ | hy
      · exact hx (gf_slot H hi)
      · exact hn (own_eq h (hhold b hb) hc hq hy ▸ hb)
    · obtain ⟨a1, a2⟩ := hF r hr
      obtain ⟨i, hi, e1, h3, h4⟩ := gf_in hq a1
      have h5 := gf_slot H hi
      refine ⟨by rw [e1]; exact gf_ret H h.rsp hSr hi, fun hy ↦ ?_⟩
      rcases out_cases h hc hO hy with ⟨j, hj, e2, l, hl, h6, h7⟩ | hy
      · have b1 := H.gf_nat (o := i) (by omega)
        have b2 := H.gf_nat (o := j) (by omega)
        rw [← e1] at b1
        rw [← e2] at b2
        have := a2 l hl
        omega
      · exact h.own_stk H hc hy (e1 ▸ h5)
  · rcases hq with hq | hq
    · exact hrt.2.2.2.1 q hq hx
    · rcases out_cases h hc hO hq with ⟨i, hi, rfl, -⟩ | hq
      · exact h.stk_rt H (gf_slot H hi) (.inl hx)
      · exact (live_byte h.la (h.own.live _ hc) hq).2 hx

/-- **A closure is called** that writes places of the frame, the ranges `L1`, and parts of the block `c`. -/
theorem Path.out (H : Home') (hps : PsIn rw ps t) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) (P : Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hSr : Sr + 3184 ≤ S)
    {l : Label} {P0 : MachineData → Prop} {Q0 : MachineData → DataMem → Prop} {outs : MachineData → List (BitVec 64 × Nat)} (hspec : Spec (Kraken.label! l) P0 fun m m' ↦ TaskPost Sr (outs m) (Q0 m) m m')
    (hpc : st.pc = Kraken.label! l) (hc : c ∈ l1 ++ l2) (hn : c ∉ hold) (hO : ∀ r ∈ outs st.data, OutIn m0 L1 c r) (hP : RtPre rt Sr σ' st.data → CallRule st.data → P0 st.data) (hL : within L1 L = true) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 L1 st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ b ∈ l1 ++ pv.block 1 ++ l2, b ≠ c → ∀ q, InRange b.1 b.2 q → st'.data.dmem.get? q = st.data.dmem.get? q) → (∀ q, InRange c.1 c.2 q → ¬ InRegions (outs st.data) q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Q0 st.data st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hcm : c ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hc).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have pin : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  have pc : ∀ x ∈ pv.block 1, x ≠ c := fun x hx e ↦ by
    have h1 := List.nodup_append.mp (own_nodup P.kept)
    have h2 := List.nodup_append.mp h1.1
    exact (List.mem_append.mp hc).elim (fun h ↦ h2.2.2 c h x hx e.symm) fun h ↦ h1.2.2 x (List.mem_append_right _ hx) c h e
  have fil : ∀ {b}, b ∈ l1 ++ pv.block 1 ++ l2 → b ≠ c → b ∈ (l1 ++ pv.block 1 ++ l2).filter (· ≠ c) := fun {b} h1 h2 ↦ List.mem_filter.mpr ⟨h1, by simpa using h2⟩
  refine pure_step H hspec hSr P.kept hpc hP hs (kp := (l1 ++ pv.block 1 ++ l2).filter (· ≠ c)) (X := InRegions (outs st.data)) (V := fun _ ↦ False) (L := L1) (fun _ h ↦ (List.mem_filter.mp h).1) (fun m' hq ↦ ?_) (fun q hq ↦ ?_)
    fun st' hq hk ha hsm ↦ ?_
  · obtain ⟨h1, h2, h3, -⟩ := hq
    exact ⟨h2, fun q hq ↦ h3 q fun hx ↦ hq hx.symm, h1⟩
  · exact (out_cases P.kept hcm hO hq).elim .inl fun h ↦ .inr (.inr ⟨c, hcm, fun h ↦ by simpa using (List.mem_filter.mp h).2, h⟩)
  · exact cont st' ha.pc (P.after hk ha hL (fun _ h ↦ h) (fun b hb ↦ fil (P.mem hb) fun e ↦ hn (e ▸ hb)) P.sub (tr_after H hps hop P.tr hk ha fun b hb ↦ ⟨pin b hb, fil (pin b hb) (pc b hb)⟩)) ha.frame ha.regs
      (fun b hb hne ↦ ha.blocks b (fil hb hne)) (fun q hq hn ↦ hsm c hcm q hq hn) hq.2.2.2 ha.reach

/-- **`__rust_alloc(n, 8)`**: a refusal, or a block more. -/
theorem Path.alloc (H : Home') (hps : PsIn rw ps t) (hal : RustAllocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) {n : Nat}
    (P : Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Kraken.label! rustAllocLabel) (hdi : (reg st.data .rdi).toNat = n) (hsi : (reg st.data .rsi).toNat = 8) (hn : 0 < n) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' l2', (reg st'.data .rax = 0 ∧ l2' = l2 ∧ Host.refuses ∨ reg st'.data .rax ≠ 0 ∧ (reg st'.data .rax).toNat % 8 = 0 ∧ l2' = (reg st'.data .rax, n) :: l2) → Path' L hold h0 lines (depth m0) l1 l2' σ'' pv sp bytes st'.data →
      After m0 rw s0 st rustAllocLabel [] (l1 ++ pv.block 1 ++ l2) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine rust_alloc_step H hal hSr P.kept hpc hdi hsi hn hs fun st' σ'' own' hc hk ha ↦ ?_
  have pin : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  rcases hc with ⟨hx, rfl, why⟩ | ⟨hx, h8, rfl⟩
  · exact cont st' σ'' l2 (.inl ⟨hx, rfl, why⟩) (P.after hk ha (by unfold within; rfl) (fun _ h ↦ h) (fun b hb ↦ P.mem hb) P.sub (tr_after H hps hop P.tr hk ha fun b hb ↦ ⟨pin b hb, pin b hb⟩)) ha
  · refine cont st' σ'' _ (.inr ⟨hx, h8, rfl⟩) (P.after (hk.perm List.perm_middle) ha (by unfold within; rfl) (fun _ h ↦ h) (fun b hb ↦ P.mem hb) (fun b hb ↦ ?_)
      (tr_after H hps hop P.tr hk ha fun b hb ↦ ⟨List.mem_cons_of_mem _ (pin b hb), pin b hb⟩)) ha
    exact (List.mem_append.mp (P.sub b hb)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **The stretch over writes to the frame and to the block `c`**, which it does not hold. -/
theorem Path.wrote (H : Home') (hps : PsIn rw ps t) {f f' : Nat} {m m' : MachineData} (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes m) (hk : KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines (l1 ++ pv.block 1 ++ l2) m')
    (hb : reg m' .rbp = reg m .rbp) (h13 : reg m' .r13 = reg m .r13) (hf : FrSame m0 L1 m.dmem m'.dmem) (hL : within L1 L = true) (hc : c ∈ l1 ++ l2) (hn : c ∉ hold)
    (hs : ∀ q, ¬ scratchRet m0 S q → ¬ InRange c.1 c.2 q → m'.dmem.get? q = m.dmem.get? q) : Path' L hold h0 lines f' l1 l2 σ' pv sp bytes m' := by
  have hcm : c ∈ l1 ++ pv.block 1 ++ l2 := (List.mem_append.mp hc).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have pc : ∀ x ∈ pv.block 1, x ≠ c := fun x hx e ↦ by
    have h1 := List.nodup_append.mp (own_nodup P.kept)
    have h2 := List.nodup_append.mp h1.1
    exact (List.mem_append.mp hc).elim (fun h ↦ h2.2.2 c h x hx e.symm) fun h ↦ h1.2.2 x (List.mem_append_right _ hx) c h e
  have own : ∀ b ∈ l1 ++ pv.block 1 ++ l2, b ≠ c → ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q := fun b hb hne q hq ↦ hs q (P.kept.own_stk H hb hq) fun hx ↦ hne (own_eq P.kept hb hcm hq hx)
  refine ⟨hk, hb.trans P.rbp, h13.trans P.r13, P.frame.into hf hL, P.sub, P.own.trans fun b hb q hq ↦ own b (P.mem hb) (fun e ↦ hn (e ▸ hb)) q hq, ?_⟩
  refine ProverAsm.Bus.X64.Products.Frame.TranscriptIn.keep P.tr (fun q ⟨r, hr, hq⟩ ↦ ?_) (ProverAsm.Transcript.X64Tier.ProverStateAt.live P.tr.2)
  rcases ps_blocks hps hr with hr | hr
  · exact hs q (fun hx ↦ H.stk_blocks hx (inl_reg ⟨r, hr, hq⟩)) fun hx ↦ P.kept.own_rw H hcm hx ⟨r, hr, hq⟩
  · exact own r (List.mem_append_left _ (List.mem_append_right _ hr)) (pc r hr) q hq

end

#guard_axioms Path.alloc
#guard_axioms out_pre
#guard_axioms Path.out

end ProverAsm.Bus.X64.Products.Kit
