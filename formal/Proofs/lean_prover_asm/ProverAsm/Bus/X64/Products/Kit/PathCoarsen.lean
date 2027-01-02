module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Bus.X64.Coarsen.Spec
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Heavy

/-!
# A stretch: the call of `gkr::coarsen`

`Path.coarsen`: the runs at RSI, which lie in a held block, are coarsened by one level into a new `Vec` at a place of the frame, whose block the stretch holds from there on.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript ProverAsm.Contract.Bus.Balance
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Products.Frame (Buf)
open ProverAsm.Bus.X64.Coarsen (CoarsenAbort)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

public section

/-- `coarsen` is one of the functions that `prove_products_with` calls. -/
theorem coarsen_site : (((callsIn productsCode 0 productsCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains coarsenLabel = true := by
  set_option maxRecDepth 100000 in decide +kernel

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {ps : BitVec 64} {t : PsArgs} {L : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {h0 : MachineData} {lines : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr}
  {sp : Sponge} {bytes : List UInt8} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop} {o : Nat} {ones : List (Nat × Nat)}

local notation "Path'" => Path rt S σ T pool wp tb cell sc blocks W m0 ps t
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

/-- **The regions of the call**: the place of the result, and the runs, which lie in the held block `b`. -/
theorem coarsen_regions (H : Home') {own : List (BitVec 64 × Nat)} {m : MachineData} (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines own m) (hSr : Sr + 3184 ≤ S) (ho : o + 24 ≤ 3072) {p : BitVec 64}
    {n : Nat} (hb : n ≠ 0 → ∃ b ∈ own, b.1 = p ∧ 16 * n ≤ b.2) : Regions σ' m Sr ((gf m0 o, 24) :: if n = 0 then [] else [(p, 16 * n)]) := by
  have h1 := H.depth
  have frm : ∀ q, InRange (gf m0 o) 24 q → Mine S rw own m0 q ∧ ¬ scratchRet m Sr q := fun q hq ↦ by
    obtain ⟨i, hi, rfl, -⟩ := gf_in hq ho
    have h3 := H.rsp
    have h4 := H.room
    have h5 := H.gf_nat (o := i) (by omega)
    exact ⟨.inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩, gf_ret H h.rsp hSr hi⟩
  have up : ∀ q, scratchRet m Sr q → scratchRet m0 S q := fun q hq ↦ stk_ret H (h.callee_ret H (by omega) (by omega) hq)
  by_cases h0 : n = 0
  · rw [ite_eq_left h0]
    refine Lent.regions H h (by have := H.room; omega) (by omega) (by omega) (fun r hr ↦ ?_) (fun r hr h0 ↦ ?_) (List.pairwise_singleton _ _)
    · rw [List.mem_singleton.mp hr]; exact ⟨gf_wrap H ho, frm⟩
    · rw [List.mem_singleton.mp hr] at h0; cases h0
  rw [ite_eq_right h0]
  obtain ⟨b, hm, rfl, hle⟩ := hb h0
  have hw := (own_live h hm).2.1
  have hw' : NoWrap b.1 (16 * n) := by unfold NoWrap at hw ⊢; omega
  have inb : ∀ q, InRange b.1 (16 * n) q → InRange b.1 b.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hle
  refine Lent.regions H h (by have := H.room; omega) (by omega) (by omega) (fun r hr ↦ ?_) (fun r hr hr0 ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨gf_wrap H ho, frm⟩
    · rw [List.mem_singleton.mp hr]
      exact ⟨hw', fun q hq ↦ ⟨.inr (.inr ⟨b, hm, inb q hq⟩), fun hx ↦ h.own_stk H hm (inb q hq) (up q hx)⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · cases hr0
    · rw [List.mem_singleton.mp hr] at hr0; simp only at hr0; omega
  · rw [List.mem_singleton.mp hr]
    refine Fragment.apart_of_disjoint (Nat.zero_lt_succ 23) (by omega) (gf_wrap H ho) hw' fun q h6 h7 ↦ ?_
    obtain ⟨i, hi, rfl, -⟩ := gf_in h6 ho
    exact h.own_stk H hm (inb _ h7) (gf_slot H hi)

set_option maxHeartbeats 1000000 in
/-- **`gkr::coarsen`** of the runs at RSI, with the result at `o` in the frame. -/
theorem Path.coarsen (H : Home') (hps : PsIn rw ps t) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) (P : Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hspec : CoarsenAbort rt Sr) (hSr : Sr + 3184 ≤ S)
    (hpc : st.pc = Kraken.label! coarsenLabel) (hdi : reg st.data .rdi = gf m0 o) (ho : o + 24 ≤ 3072) (hdx : (reg st.data .rdx).toNat = ones.length) (hr : RangesAt st.data.dmem (reg st.data .rsi) ones) (hn : ones.length + 1 < 2 ^ 52)
    (hb : ones.length ≠ 0 → ∃ b ∈ l1 ++ pv.block 1 ++ l2, b.1 = reg st.data .rsi ∧ 16 * ones.length ≤ b.2) (hL : within [(o, o + 24)] L = true) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' (c : Buf), st'.pc = retOf st.data → Path' L hold h0 lines (depth m0) l1 (c.block 16 ++ l2) σ'' pv sp bytes st'.data → FrSame m0 [(o, o + 24)] st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem →
      c.At st'.data.dmem (gf m0 o) (ProverAsm.Model.Gkr.coarsen ones 1).length → RangesAt st'.data.dmem c.ptr (ProverAsm.Model.Gkr.coarsen ones 1) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have pin : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  have hperm : ∀ c : Buf, (l1 ++ pv.block 1 ++ (c.block 16 ++ l2)).Perm (c.block 16 ++ (l1 ++ pv.block 1 ++ l2)) := fun c ↦ List.perm_append_comm_assoc _ _ _
  refine callee_step H (E := ProverX64V3Clmul.Runtime.AllocAbort) (Q := CoarsenPost rt Sr σ' ones st.data) hSr P.kept hpc (fun h1 h2 ↦ ?_) hs (fun st' h1 h2 ↦ .done _ (stop st' (refused_sub_of coarsen_site hs hpc h1 h2))) fun m' hq ↦ ?_
  · have hpre : CoarsenPre rt Sr σ' ones st.data := ⟨h2, h1, by rw [hdi]; exact fun i hi ↦ P.kept.stk_map H (show scratchRet m0 S (gf m0 o + BitVec.ofNat 64 i) by rw [← gf_add]; exact H.slot_stk (by omega)), hdx, hr, by rw [hdi]; exact coarsen_regions H P.kept hSr ho hb⟩
    have := hspec σ' ones hn st.data hpre
    rw [← hpc] at this
    exact this
  obtain ⟨σ'', p, cap, hdf, hrt, hng, -, hv, hra, hcap, -, hlv, hh⟩ := hq
  rw [hdi] at hrt hv hcap
  let c : Buf := ⟨p, cap⟩
  have hAt : c.At m'.dmem (gf m0 o) (ProverAsm.Model.Gkr.coarsen ones 1).length := by
    obtain ⟨cap', v0, v1, v2, v3, v4, v5, v6⟩ := hv
    obtain rfl := ProverAsm.Contract.Layout.usize_unique v0 hcap
    exact ⟨v0, v1, v2, v3, v4, v5, v6⟩
  have hlive : ∀ b, b ∈ σ''.live ↔ (b ∈ σ'.live ∧ b ∉ ([] : List (BitVec 64 × Nat))) ∨ b ∈ c.block 16 := fun b ↦ by
    unfold Buf.block
    rcases hlv with ⟨h0, h1⟩ | ⟨h0, -, h1⟩
    · rw [ite_eq_left h0, h1]; simp
    · rw [ite_eq_right h0, h1]; simp [c, or_comm]
  have hnd : (c.block 16 ++ (l1 ++ pv.block 1 ++ l2)).Nodup := by
    unfold Buf.block
    rcases hlv with ⟨h0, h1⟩ | ⟨h0, -, h1⟩
    · rw [ite_eq_left h0]; exact own_nodup P.kept
    · rw [ite_eq_right h0]; exact cons_nodup hrt.2.2.1 h1 (fun c hc ↦ P.kept.own.live c hc) (own_nodup P.kept)
  refine ⟨σ'', InRange (gf m0 o) 24, fun _ ↦ False, fun _ ↦ False, [], c.block 16, l1 ++ pv.block 1 ++ (c.block 16 ++ l2), l1 ++ pv.block 1 ++ l2, [(o, o + 24)], hrt, hh, hdf, hlive, fun _ h ↦ absurd h List.not_mem_nil,
    fun b hb ↦ ⟨hb, List.not_mem_nil⟩, fun q hq ↦ ?_, fun q hq ho' ↦ ?_, fun _ h ↦ h.elim, fun b hb q hq ↦ ?_, fun b hb ↦ ?_, (hperm c).nodup_iff.mpr hnd, fun st' e hk ha _ ↦ ?_⟩
  · obtain ⟨i, hi, e, h3, h4⟩ := gf_in hq ho
    exact .inr (.inl ⟨i, hi, e, _, List.mem_singleton_self _, h3, h4⟩)
  · exfalso
    obtain ⟨i, hi, e, -, -⟩ := gf_in hq ho
    exact P.kept.stk_rt H (e ▸ gf_slot H hi) ((hng q ho').imp_right .inl)
  · unfold Buf.block at hb
    rcases hlv with ⟨h0, h1⟩ | ⟨h0, h2, h1⟩
    · rw [ite_eq_left h0] at hb; cases hb
    · rw [ite_eq_right h0] at hb
      obtain rfl := List.mem_singleton.mp hb
      have := (h2.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
  · exact (List.mem_append.mp ((hperm c).mem_iff.mp hb)).elim .inr fun h ↦ .inl ⟨h, List.not_mem_nil⟩
  · subst e
    have pin' : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ (c.block 16 ++ l2) := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
    refine cont st' σ'' c ha.pc (P.after hk ha hL (fun _ h ↦ h) (fun b hb ↦ P.mem hb) (fun b hb ↦ ?_) (tr_after H hps hop P.tr hk ha fun b hb ↦ ⟨pin' b hb, pin b hb⟩)) ha.frame ha.regs ha.blocks hAt hra ha.reach
    exact (List.mem_append.mp (P.sub b hb)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.Kit.Path.coarsen
