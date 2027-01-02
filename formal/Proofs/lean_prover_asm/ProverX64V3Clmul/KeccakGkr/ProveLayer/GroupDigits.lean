module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.TaskWeights
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupModel
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.TaskWeights
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: a group's digits (x86-64)

`digits_run`: from directive `385` to `406`: the block `g` has the byte `d` of each of the claim's `1600` weights, one in a word.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Callees (digitOf)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The claim's weights. -/
def wF (c : LCall) (j : Nat) : E := c.cl.weights.toArray.getD j 0

/-- **The digit `d` of each weight.** -/
def digF (c : LCall) (d : Nat) : Nat → Nat := fun p ↦ digitOf (wF c p) d

/-- Two elements of the claim at RDX, two words of the block at R13. RAX has the limb `q`. -/
def dgS (q : Nat) : SState := withB [frAl] (withV [] (vS [48, 16] [1] [(.rsp, .ptr 0 16), (.rax, .lit q)] [] [] [(.reg .rdx, 1, 40), (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rcx) (.lit 8)), 2, 8)]))
def dgV (q j : Nat) : Sym := .un (.zext .W8) .W32 (.bin .shr .W64 (.load 1 (24 * j + 8 * q) 8) (.reg .r12))
/-- What the loop keeps. -/
def dgR : List Reg64 := [.rsi, .r12, .r13, .r14, .r15, .rbx]
def toDg (q j : Nat) (b : Bool) (ax : Nat) : To where
  stop := .at j
  regs := same dgR ++ [(.rax, .lit ax), (.rcx, .bin .add .W64 (.lit 2) (.reg .rcx)), (.rdx, .bin .add .W64 (.lit 48) (.reg .rdx))]
  words := [(2, 0, dgV q 0), (2, 8, dgV q 1)]
  fr := [(11472, 11496)]
  hp := [(2, [(0, 16)])]
  conds := [(.not (.cmp .eq .W64 (.bin .add .W64 (.lit 2) (.reg .rcx)) (.lit 1601)), b)]

end

public section

sym_walk kdg0 := run Rows.layerCode jumpTargets [385, 406] 385 (dgS 0)
sym_walk kdg1 := run Rows.layerCode jumpTargets [385, 406] 385 (dgS 1)
sym_walk kdg2 := run Rows.layerCode jumpTargets [385, 406] 385 (dgS 2)

theorem okdg : ∀ q < 3, ∃ lv, run Rows.layerCode jumpTargets [385, 406] 385 (dgS q) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toDg q 385 true q, toDg q 406 false 8].any (·.ok lf)) = true
  | 0, _ => ⟨_, kdg0, by heavy_decide⟩
  | 1, _ => ⟨_, kdg1, by heavy_decide⟩
  | 2, _ => ⟨_, kdg2, by heavy_decide⟩
  | _ + 3, h => absurd h (by omega)

theorem digF_lt (c : LCall) (d p : Nat) : digF c d p < 256 := Nat.mod_lt _ (by decide)

theorem digit_lm (x : E) {d : Nat} (hd : d < 24) : digitOf x d = ((lm x (d / 8)).toNat >>> (8 * (d % 8))) % 256 := by
  have : ∀ q < 3, ProverAsm.Model.KeccakGkr.Clmul.limbsOf x q = lm x q
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | _ + 3, h => absurd h (by omega)
  unfold digitOf
  rw [this _ (by omega)]

section
variable [Host] {k : Nat} {c : LCall} {P d₀ : Nat} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st s : MachineState} {g : BitVec 64}

omit [Host] in
/-- The claim's weights in memory. -/
theorem LRun.claim_w [Kraken.Labels] (he : LEntry c) (N : Nums c P d₀) {m : MachineData} (h : LRun c lines bl sp' pf' pv σc m) : NoWrap c.wb.1 (24 * 1600) ∧ EsF m.dmem c.wb.1 1600 (wF c) ∧ ∀ q, InRange c.wb.1 (24 * 1600) q → ClB c q := by
  obtain ⟨-, h1, h2, h3⟩ := h.claim_vec he (b := c.wb) (xs := c.cl.weights) (.inr ⟨rfl, rfl⟩)
  rw [N.weights] at h1 h3
  refine ⟨h1, fun i hi ↦ ?_, h3⟩
  have hi' : i < c.cl.weights.length := by rw [N.weights]; exact hi
  have e : wF c i = c.cl.weights[i] := by unfold wF; simp [hi']
  rw [e]
  exact h2 i hi'

/-- **The digits of a group**, two a turn. -/
theorem digits_run (hp : Placed Rows.layerCode k) (he : LEntry c) (N : Nums c P d₀) {d : Nat} (hd : d < 24) (hb : (g, 12800) ∈ bl) (r12 : reg s.data .r12 = BitVec.ofNat 64 (8 * (d % 8)))
    (r13 : reg s.data .r13 = g) : ∀ m i, m + 1 + i = 800 → ∀ st, AtL k c lines bl sp' pf' pv σc 385 st → Ke c dgR [(0, 16), (11472, 11496)] (fun _ ↦ False) (InRange g 12800) σc σc s st → reg st.data .rax = BitVec.ofNat 64 (d / 8) →
      reg st.data .rcx = BitVec.ofNat 64 (2 * i + 1) → reg st.data .rdx = c.wb.1 + BitVec.ofNat 64 (48 * i + 40) → Arr 8 st.data.dmem g (2 * i) (digF c d) →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 406 st' ∧ Ke c dgR [(0, 16), (11472, 11496)] (fun _ ↦ False) (InRange g 12800) σc σc s st' ∧ reg st'.data .rax = 8#64 ∧ Arr 8 st'.data.dmem g 1600 (digF c d)) st := by
  have hq : d / 8 < 3 := by omega
  have hr : 8 * (d % 8) < 64 := by omega
  intro m
  induction m with
  | zero | succ m ih => ?_
  all_goals
    intro i hi st H K rax rcx rdx hA
    obtain ⟨c1, c2, c3⟩ := H.run.claim_w he N
    have c1' : c.wb.1.toNat + 24 * 1600 ≤ 2 ^ 64 := c1
    have r12' := (K.regs .r12 (by simp [dgR])).trans r12
    have r13' := (K.regs .r13 (by simp [dgR])).trans r13
    have hsc : ∀ q, InRange (c.wb.1 + BitVec.ofNat 64 (24 * (2 * i))) 48 q → ClB c q := fun q hq ↦ c3 q (inRange_sub hq (by omega))
    have hnc : NoWrap (c.wb.1 + BitVec.ofNat 64 (24 * (2 * i))) 48 := by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
    have hsg : Sub (g, 12800) g 12800 := Sub.refl _
    have hgw : g.toNat + 12800 ≤ 2 ^ 64 := (H.run.block_reg he hb).2.2.1
    have val : ∀ j < 2, (dgV (d / 8) j).eval (VEnv st.data c.dc [(c.wb.1 + BitVec.ofNat 64 (24 * (2 * i)), 48), (g + BitVec.ofNat 64 (16 * i), 16)] [1] fun _ ↦ 0) = BitVec.ofNat 64 (digF c d (2 * i + j)) := fun j hj ↦ by
      unfold dgV digF
      simp only [ev_un, ev_bin, ev_loadE, ev_reg, env_reg, r12']
      rw [load_ap rfl (ld_limb c2 (i := 2 * i) (j := j) (by omega) hq), byte_ap _ hr, digit_lm _ hd]
    refine H.goW hp he [(c.wb.1 + BitVec.ofNat 64 (24 * (2 * i)), 48), (g + BitVec.ofNat 64 (16 * i), 16)] (fun _ ↦ 0) (okdg _ hq) ⟨rfl, rfl, trivial⟩ rfl
      ⟨H.run.clb_reg he (by decide) hnc hsc, hsg.reg he H.run hb (by decide) (by omega), trivial⟩ (ap_two ?_) ⟨rax, trivial⟩ trivial ⟨?_, ?_, trivial⟩ trivial ⟨frAl_ok he, trivial⟩ trivial ?_ ?_
    · have := apart_sub (H.run.claim_apart he hb (by decide) c1 c3) (H.run.block_reg he hb).2.2.1 c1 (o := 16 * i) (o' := 24 * (2 * i)) (m := 16) (m' := 48) (by decide) (by decide) (by show 16 * i + 16 ≤ 12800; omega) (by omega)
      exact this
    · show reg st.data .rdx = c.wb.1 + BitVec.ofNat 64 (24 * (2 * i)) + BitVec.ofNat 64 40
      rw [rdx, Prove.add_add_ofNat]
      congr 2
      omega
    · show (Sym.bin _ _ _ _).eval _ = g + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8
      ev [r13', rcx]
      rw [ProverX64V3Clmul.Trace.add_apply, Prove.add_add_ofNat]
      congr 2
      omega
    · exact ⟨fun q hq ↦ .inr ⟨_, hb, hsg.inR (by omega) (heap1 rfl rfl hq)⟩, fun q hq ↦ .inr ⟨_, hb, hsg.inR (by omega) (heap1 rfl rfl hq)⟩, trivial⟩
    have key : ∀ j b ax st', Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc [(c.wb.1 + BitVec.ofNat 64 (24 * (2 * i)), 48), (g + BitVec.ofNat 64 (16 * i), 16)] [1] fun _ ↦ 0) (toDg (d / 8) j b ax) st st' →
        Ke c dgR [(0, 16), (11472, 11496)] (fun _ ↦ False) (InRange g 12800) σc σc s st' ∧ reg st'.data .rax = BitVec.ofNat 64 ax ∧ reg st'.data .rcx = BitVec.ofNat 64 (2 * (i + 1) + 1) ∧
          reg st'.data .rdx = c.wb.1 + BitVec.ofNat 64 (48 * (i + 1) + 40) ∧ Arr 8 st'.data.dmem g (2 * (i + 1)) (digF c d) := fun j b ax st' W ↦ by
      refine ⟨K.tt (W.kd rfl (by simp [toDg, same, dgR]) (fun _ h ↦ h) fun q hq ↦ hsg.inR (by omega) (heap1 rfl rfl hq)), W.reg (v := .lit ax) (by simp [toDg]) rfl,
        W.reg (v := .bin .add .W64 (.lit 2) (.reg .rcx)) (by simp [toDg]) ?_, W.reg (v := .bin .add .W64 (.lit 48) (.reg .rdx)) (by simp [toDg]) ?_, ?_⟩
      · ev [rcx]; congr 1; omega
      · ev [rdx]; rw [ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, Prove.add_add_ofNat]; congr 2
      · have w0 := W.words (2, 0, dgV (d / 8) 0) (by simp [toDg])
        have w1 := W.words (2, 8, dgV (d / 8) 1) (by simp [toDg])
        rw [val 0 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (digF_lt ..) (by decide))] at w0
        rw [val 1 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (digF_lt ..) (by decide))] at w1
        change WordAt _ (g + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 0) 8 _ at w0
        change WordAt _ (g + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) 8 _ at w1
        rw [Prove.add_add_ofNat] at w0 w1
        have h1 : Arr 8 st'.data.dmem g (2 * i + 1) (digF c d) := hA.push (by rw [show 8 * (2 * i) = 16 * i + 0 by omega]; exact w0) fun j' hj' ↦ W.off he H.run hb hsg (o := 16 * i) (m := 16) rfl rfl (by omega) (by omega) (.inl (by omega))
        exact h1.push (by rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega]; exact w1) fun _ _ ↦ rfl
  · refine ⟨fun st' _ W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · have := W.conds _ (List.mem_singleton_self _)
      ev [rcx] at this
      simp at this
      omega
    · obtain ⟨k1, k2, -, -, k5⟩ := key _ _ _ st' W
      rw [show 2 * (i + 1) = 1600 by omega] at k5
      exact .done _ ⟨H', k1, k2, k5⟩
  · refine ⟨fun st' H' W ↦ ?_, fun st' _ W ↦ ?_, trivial⟩
    · obtain ⟨k1, k2, k3, k4, k5⟩ := key _ _ _ st' W
      exact ih (i + 1) (by omega) st' H' k1 k2 k3 k4 k5
    · have := W.conds _ (List.mem_singleton_self _)
      ev [rcx] at this
      simp at this
      omega

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.digits_run
