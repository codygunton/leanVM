module

public import ProverAsm.Whir.Open.Claims.Append
public import ProverAsm.Whir.Open.Claims.PushKit
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Target.Calls
import ProverAsm.Heavy

/-!
# A new table of factors (x86-64)

`go_table`: a call of `extend_table` with an empty `Vec` in the frame. It returns with the table of the factors in a block that the body takes, or the run ends at a refused allocation.
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.ExtendTable (ExtendSpec)
open ProverAsm.Whir.Open.Claims (facs_same ext_tables ext_label)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k ke : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {Te : Model.Whir.StackOpen.Terms} {F : List E} {more more' L : List (Nat × Nat)}
  {s0 c : MachineState} {calls : List LibSite} {R : MachineState → Prop}

local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

theorem table_size {n : Nat} {fs : List Factor} (h : fs.length = n) : (extendTable #[] fs).size = 2 ^ n := by
  rw [(extendTable_getD _ _).1, h]
  exact Nat.zero_add _

/-- **The table of the factors `fs`**, which are in the block `b` from `q` on, in the `Vec` at `o`, which was empty. -/
theorem go_table {o q : Nat} {b : BitVec 64 × Nat} {fs : List Factor} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hx : ExtendSpec ke rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (ho : o + 24 + 48 ≤ openFrame) (B : Built' σ' own x Te F more m)
    (hc : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own c.data ∧ Same m0 a.ps L own m.dmem c.data.dmem) (hL : keepsAll (L ++ [(o, o + 24)]) = true) (hk : keepsWords (L ++ [(o, o + 24)]) more' = true)
    (hs : ∀ w ∈ more', w ∈ more) (hb : b ∈ x) (hq : q + 32 * fs.length ≤ b.2) (hfs : ∀ i (hi : i < fs.length), FactorAt m.dmem (off b.1 (q + 32 * i)) fs[i]) (hlen : fs.length ≤ 51) (w0 : OfrWord m0 o 0 c.data) (w1 : OfrWord m0 (o + 8) 8 c.data)
    (w2 : OfrWord m0 (o + 16) 0 c.data) (hpc : c.pc = Kraken.label! ProverX64V3Clmul.Whir.BasisExtendTable.entryLabel) (hdi : reg c.data .rdi = ofr m0 o) (hsi : reg c.data .rsi = off b.1 q) (hdx : reg c.data .rdx = BitVec.ofNat 64 fs.length) (hr : Reaches s0 c)
    (cont : ∀ r σ2 own2 tp cap, r.pc = retOf c.data → (∀ g, calleeSaved g = true → reg r.data g = reg c.data g) → Reaches s0 r → Same m0 a.ps (L ++ [(o, o + 24)]) own m.dmem r.data.dmem → Same m0 a.ps [(o, o + 24)] own c.data.dmem r.data.dmem →
      2 ^ fs.length ≤ cap → cap < 2 ^ 63 → VecOfAt r.data.dmem (ofr m0 o) tp 24 8 (EAt r.data.dmem) (extendTable #[] fs).toList →
      Built' σ2 own2 ((tp, 24 * cap) :: x) Te F ((o, cap) :: (o + 8, tp.toNat) :: (o + 16, 2 ^ fs.length) :: more') r.data → Eventually (step1 Host.exe) R r)
    (stop : ∀ z, StageStop (openStage k calls) s0 z → R z) : Eventually (step1 Host.exe) R c := by
  have hF : openFrame = 18056 := rfl
  obtain ⟨hk1, hs1⟩ := hc
  have hbo : b ∈ own := B.mid.held _ (List.mem_append_left _ hb)
  have hsz := table_size (fs := fs) rfl
  obtain ⟨t1, t2, t3⟩ := ext_tables E
  have u0 : UsizeAt c.data.dmem (ofr m0 o) 0 := usizeAt_of_wordAt w0 (by decide)
  have hv0 : VecOfAt c.data.dmem (ofr m0 o) 8#64 24 8 (EAt c.data.dmem) ([] : List LeanVM.Parameters.E) := by
    refine ⟨⟨0, u0, Nat.le_refl _, by decide⟩, ?_, ?_, by decide, by decide, by unfold NoWrap; decide, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    · rw [ofr_off]; exact usizeAt_of_wordAt w1 (by decide)
    · rw [ofr_off]; exact usizeAt_of_wordAt w2 (by decide)
  have hb0 : vecBlock c.data.dmem (ofr m0 o) 24 = [] := by unfold vecBlock; rw [usize_word u0]; rfl
  have hold : ∀ b ∈ vecBlock c.data.dmem (ofr m0 o) 24, b ∈ own := fun b hb ↦ by rw [hb0] at hb; cases hb
  have hsl := slot_lent E.home hk1 (by omega) hSr (o := o) (k := 24) (by omega)
  have hoff : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ InRange (ofr m0 o) 24 q := fun b hb q h1 h2 ↦ hk1.own_stk E.home hb h1 (hsl.2 q h2)
  refine extend_step (L := [(o, o + 24)]) (v := ofr m0 o) (o := q) (b := b) (fs := fs) E.home E.args hx t1 t2 t3 hSr (by omega) (by decide) hk1 hpc hdi hsi hdx hv0 hold (spot_slot (o := o) (k := 24) E.home E.args hk1 (by omega) hSr hold ho) hbo
    (fun h ↦ by rw [hb0] at h; cases h) (fun q h1 h2 ↦ hoff _ hbo q h2 h1) hq (fun j hj ↦ by rw [off_off]; exact facs_same hs1.held hbo (by omega) (hfs j hj)) (by omega) (by rw [List.length_nil, Nat.zero_add]; exact Nat.pow_le_pow_right (by decide) hlen) hr
    (fun r σ2 new hpc2 _ hst hr2 hk2 hn hfr hv2 ↦ ?_) fun y hy ha ↦ stop y (.sub (d := SubSite.place _ ProverX64V3Clmul.Runtime.AllocAbort) (by rw [Target.open_subs]; exact Target.stage_sub ext_label) hr hpc ⟨hy, ha⟩)
  rw [hb0] at hk2 hst hfr
  obtain ⟨tp, hv2⟩ := hv2
  have hp : 0 < 2 ^ fs.length := Nat.two_pow_pos _
  obtain ⟨⟨cap, c0, c1, c2⟩, c3, c4, -⟩ := id hv2
  rw [Array.length_toList, hsz] at c1 c4
  have hnew : new = [(tp, 24 * cap)] := hn.trans (by unfold vecBlock; rw [usize_word c0, usize_word c3, ofNat_toNat', ite_eq_right (by omega)])
  subst hnew
  have hS2 := (show Same m0 a.ps _ own c.data.dmem r.data.dmem from ⟨hst.fr, fun b hb q hq ↦ hst.own b hb List.not_mem_nil q hq (hoff b hb q hq), hst.ps⟩)
  have hS := hs1.trans hS2 fun _ h ↦ h
  have hnm := (hfr _ List.mem_cons_self).resolve_right List.not_mem_nil
  have hin : ∀ c ∈ own, c ∈ swapped own [] [(tp, 24 * cap)] := fun c hc ↦ mem_swapped.mpr (.inr ⟨hc, List.not_mem_nil⟩)
  have hxo : ∀ b ∈ x, b ∈ own := fun b hb ↦ B.mid.held b (List.mem_append_left _ hb)
  have B2 := B.quiet (x' := (tp, 24 * cap) :: x) (more' := more') hk2 ⟨hS.frame, hS.held.sub fun b hb ↦ (List.mem_filter.mp hb).1, hS.state⟩ hL (fun b hb _ ↦ hin b hb)
    (fun c hc ↦ ?_) (List.nodup_cons.mpr ⟨fun hx ↦ hnm (hxo _ hx), (List.nodup_append.mp B.busy_nodup).1⟩) (fun c hc ↦ ?_) (hS.words hk fun w hw ↦ B.mid.more w (hs w hw))
  · have v0 : OfrWord m0 o cap r.data := wordAt_of_usizeAt c0
    have v1 := wordAt_of_usizeAt c3
    have v2 := wordAt_of_usizeAt c4
    rw [ofr_off] at v1 v2
    exact cont r σ2 _ tp cap hpc2 hst.saved hr2 hS hS2 c1 c2 hv2 (((B2.add v2).add v1).add v0)
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact mem_swapped.mpr (.inl List.mem_cons_self)
    · exact hin _ (hxo _ hc)
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact .inr hnm
    · exact .inl hc

end

#guard_axioms go_table

end ProverAsm.Whir.Open.RingTerms
