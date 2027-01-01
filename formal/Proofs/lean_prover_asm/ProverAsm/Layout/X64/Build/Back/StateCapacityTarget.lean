import ProverAsm.Layout.X64.Build.Back.StateWindow
import ProverAsm.Layout.X64.Build.S2BPlace
import ProverAsm.Model.KeccakGkr.Stage.Adapter
import ProverAsm.Heavy

/-!
# C9.01: the window of `q_keccak` in the committed stack

The premises on the state are checked on real runs; `Runtime.Witness.Joint` shows those on the host together. No example of a state inside the call is proved here.
-/

namespace Deployment.C9.Target

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back
open LeanVM.Protocol.Verifier (qkeccak)
open ProverAsm.Model.Witness.Columns

/-- **C9.01: the shape and the extent of the Keccak state.** At the end of the carve (1038) the lanes and the layout give the shape, and the window of `q_keccak` has room for it: its address is the stack's at the layout's
offset, its `2 ^ (nLog + 6)` words are inside the stack, the bytes of the states are mapped and none of the runtime's, and they are apart from the rest of the window. The statement promises room, not initialized words.

`RtAt`: the runtime is as `σ` says, which `XEnd` does not say. Three facts of the arguments are premises, for `BuildPre` does not have them: the lanes' buffer is held, there is a lane array for each `KECCAK` row, and the
layout places `q_keccak` with 64 slots a rounded row. -/
def StateCapacity [Host] : Prop :=
  ∀ (rt : Runtime) (S : Nat) (σs σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData),
    BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 → XEnd σs m0 a g σ d →
    RtAt rt σ d.dmem → a.LanesHeld → a.blocks.size = a.trace.keccak.size →
    (∃ p, a.layout.placements.getD qkeccak none = some p ∧
      p.variableCount = (ProverAsm.Model.Orch.shape a.blocks.size).nLog + 6) →
    let sh := ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape a.blocks.size)
    let bytes := 8 * sh.slots * sh.n
    a.blocks.size = a.trace.keccak.size ∧ a.blocks.size ≤ sh.n ∧
      ∃ (wins : Array Win) (placed : Nat) (b : BitVec 64) (off : Nat),
        carve (g 94).toNat (placedOrder a.layout.placements) initW 0 = some (wins, placed) ∧
        wins[qkeccak]? = some ⟨.stack, off, 2 ^ (sh.nLog + 6)⟩ ∧
        b = g 95 + BitVec.ofNat 64 (8 * off) ∧
        WinsAt d.dmem (g 173) (baQ (g 95)) wins ∧ off + 2 ^ (sh.nLog + 6) ≤ (g 94).toNat ∧
        NoWrap b (8 * 2 ^ (sh.nLog + 6)) ∧ Mapped d.dmem b bytes ∧
        (∀ p, InRange b bytes p → ¬σ.own p) ∧
        Apart b bytes (b + BitVec.ofNat 64 bytes) (8 * 2 ^ (sh.nLog + 6) - bytes)

private theorem carve_fit {n c : Nat} {q : LeanVM.Protocol.Verifier.Placement} : ∀ {l : List (Nat × LeanVM.Protocol.Verifier.Placement)} {wins wins' : Array Win} {p p' : Nat},
    carve n l wins p = some (wins', p') → (c, q) ∈ l → q.index + 2 ^ q.variableCount ≤ n
  | (i, q') :: l, wins, wins', p, p', h, hm => by
    unfold carve at h
    split at h
    · rename_i hp
      rcases List.mem_cons.1 hm with hm | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
        rw [hp.1]; exact hp.2
      · exact carve_fit h hm
    · cases h

theorem StateCapacity_holds [Host] : StateCapacity := by
  intro rt S σs σ T pool wp cell tb sc a m0 g d hB hx hrt hL hs ⟨p, hp, hv⟩ sh bytes
  obtain ⟨-, -, hbl, -, wins, placed, hc, -, -, hW⟩ := hx
  have hsz : wins.size = 210 := by rw [carve_size _ _ _ hc]; exact Array.size_replicate
  have hlt : qkeccak < a.layout.placements.length := Classical.byContradiction fun hn ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hp
    cases hp
  have hm : (qkeccak, p) ∈ placedOrder a.layout.placements := by
    refine (placedOrder_perm _).mem_iff.2 (List.mem_filterMap.2 ⟨(some p, qkeccak), List.mem_zipIdx_iff_getElem?.2 ?_, rfl⟩)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hp
    rw [List.getElem?_eq_getElem hlt, hp]
  have hfit := carve_fit hc hm
  have hq5 : qkeccak < 210 := by decide
  have hw := carve_at (Q := p) hc (by rw [show initW.size = 210 from Array.size_replicate]; exact hq5)
    (fun q hq ↦ by
      have := mem_placed hq
      rw [hp] at this
      exact (Option.some.inj this).symm) (.inl hm)
  have hv' : p.variableCount = sh.nLog + 6 := hv
  have hw' : wins[qkeccak]? = some ⟨.stack, p.index, 2 ^ (sh.nLog + 6)⟩ := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at hw
    rw [Array.getElem?_eq_getElem (by omega), hw, hv']
  rw [hv'] at hfit
  have hpos : 0 < 2 ^ (sh.nLog + 6) := Nat.two_pow_pos _
  have hblk := hbl.1 (g 95, 8 * (g 94).toNat) (by simp [LU, LO, L1, qB]) (by simp only; omega)
  obtain ⟨⟨⟨hlive, -, hmap, hnw, -⟩, -⟩, -, -⟩ := hblk
  have hown := hrt.2.1.1 _ hlive
  simp only at hmap hnw hown
  have hnw' : (g 95).toNat + 8 * (g 94).toNat ≤ 2 ^ 64 := hnw
  have hbytes : bytes = 8 * (50 * 2 ^ sh.nLog) := by
    show 8 * (25 * (24 / LeanVM.Protocol.Verifier.keccakDepth)) * 2 ^ sh.nLog = _
    rw [show LeanVM.Protocol.Verifier.keccakDepth = 12 from rfl]
    omega
  have h64 : 2 ^ (sh.nLog + 6) = 64 * 2 ^ sh.nLog := by rw [Nat.pow_add]; omega
  have hble : bytes ≤ 8 * 2 ^ (sh.nLog + 6) := by omega
  have hbt : (g 95 + BitVec.ofNat 64 (8 * p.index)).toNat = (g 95).toNat + 8 * p.index :=
    toNat_add_ofNat _ _ (by omega)
  have hin : ∀ q, InRange (g 95 + BitVec.ofNat 64 (8 * p.index)) bytes q → ∃ i < 8 * (g 94).toNat, q = g 95 + BitVec.ofNat 64 i := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    exact ⟨8 * p.index + i, by omega, by rw [ProverAsm.Runtime.add_ofNat_add_ofNat]⟩
  refine ⟨hs, ?_, wins, placed, _, p.index, hc, hw', rfl, hW, hfit, ?_, ?_, ?_, ?_⟩
  · exact (ProverAsm.Model.Hints.le_pow_log2Ceil a.blocks.size).trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  · show _ + _ ≤ _
    rw [hbt]; omega
  · intro i hi
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hmap _ (by omega)
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := hin q hq
    exact hown i hi
  · unfold Apart
    rw [hbt, ProverAsm.Runtime.add_ofNat_add_ofNat]
    rw [toNat_add_ofNat _ _ (by omega)]; omega

#guard_axioms StateCapacity_holds

end Deployment.C9.Target
