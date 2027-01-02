module

public import ProverAsm.Bus.X64.Products.Kit.PathCoarsen
public import ProverAsm.Bus.X64.Products.Build.Hold
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Heavy

/-!
# A stretch whose code uses R13: the call of `gkr::coarsen`

`Hold.coarsen`: the runs at RSI, which lie in a held block, are coarsened by one level into a new `Vec` at a place of the frame, whose block the stretch holds from there on.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Contract.Bus.Balance
open ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Build
open ProverAsm.Bus.X64.Products.Frame (Buf)
open ProverAsm.Bus.X64.Coarsen (CoarsenAbort)

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {L : List (Nat × Nat)} {hold own : List (BitVec 64 × Nat)} {d0 : DataMem} {lines : Nat → BitVec 64 × Nat} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop} {o : Nat} {ones : List (Nat × Nat)}

local notation "Hold'" => Hold rt S σ T pool wp tb cell sc blocks rw W m0 L
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

set_option maxHeartbeats 1000000 in
/-- **`gkr::coarsen`** of the runs at RSI, with the result at `o` in the frame. -/
theorem _root_.ProverAsm.Bus.X64.Products.Build.Hold.coarsen (H : Home') (P : Hold' hold d0 lines (depth m0 + 8) own σ' st.data) (hspec : CoarsenAbort rt Sr) (hSr : Sr + 3184 ≤ S)
    (hpc : st.pc = Kraken.label! coarsenLabel) (hdi : reg st.data .rdi = gf m0 o) (ho : o + 24 ≤ 3072) (hdx : (reg st.data .rdx).toNat = ones.length) (hr : RangesAt st.data.dmem (reg st.data .rsi) ones) (hn : ones.length + 1 < 2 ^ 52)
    (hb : ones.length ≠ 0 → ∃ b ∈ own, b.1 = reg st.data .rsi ∧ 16 * ones.length ≤ b.2) (hL : within [(o, o + 24)] L = true) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' (c : Buf), st'.pc = retOf st.data → Hold' hold d0 lines (depth m0) (c.block 16 ++ own) σ'' st'.data → FrSame m0 [(o, o + 24)] st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → OwnSame own st.data.dmem st'.data.dmem →
      c.At st'.data.dmem (gf m0 o) (ProverAsm.Model.Gkr.coarsen ones 1).length → RangesAt st'.data.dmem c.ptr (ProverAsm.Model.Gkr.coarsen ones 1) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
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
  have hnd : (c.block 16 ++ own).Nodup := by
    unfold Buf.block
    rcases hlv with ⟨h0, h1⟩ | ⟨h0, -, h1⟩
    · rw [ite_eq_left h0]; exact own_nodup P.kept
    · rw [ite_eq_right h0]; exact cons_nodup hrt.2.2.1 h1 (fun c hc ↦ P.kept.own.live c hc) (own_nodup P.kept)
  refine ⟨σ'', InRange (gf m0 o) 24, fun _ ↦ False, fun _ ↦ False, [], c.block 16, c.block 16 ++ own, own, [(o, o + 24)], hrt, hh, hdf, hlive, fun _ h ↦ absurd h List.not_mem_nil,
    fun b hb ↦ ⟨hb, List.not_mem_nil⟩, fun q hq ↦ ?_, fun q hq ho' ↦ ?_, fun _ h ↦ h.elim, fun b hb q hq ↦ ?_, fun b hb ↦ ?_, hnd, fun st' e hk ha _ ↦ ?_⟩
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
  · exact (List.mem_append.mp hb).elim .inr fun h ↦ .inl ⟨h, List.not_mem_nil⟩
  · subst e
    exact cont st' σ'' c ha.pc (P.after hk ha hL P.sub fun b hb ↦ List.mem_append_right _ (P.sub b hb)) ha.frame ha.regs ha.blocks hAt hra ha.reach

end

end ProverAsm.Bus.X64.Products.Vert

#guard_axioms ProverAsm.Bus.X64.Products.Build.Hold.coarsen
