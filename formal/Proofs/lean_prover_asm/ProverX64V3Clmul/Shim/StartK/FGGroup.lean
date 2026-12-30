module

public import ProverX64V3Clmul.Shim.StartK.FGKit
public import ProverX64V3Clmul.Shim.StartK.FGChecks

/-!
# `start`'s phase F: its start (`group`)

The hint map empty (its table the static one or one `reserve_rehash` grew); no hint record: to
`l91`; else the lists' loop's head `head4` at the first record.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

section
variable [Host] {c : SC}

/-- **`group`'s facts as phase F's**: the empty map with room for the lists, the names, the
instructions, the streams' words, all the arm sizes. -/
theorem group_core {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c group (PGroup c) g s) :
    ∃ (o : List Bool) (names : List String) (prog : List Op) (lists : Nat),
      Leads (start c.hd c.ct) o (hintsAt names [] c.ct.hints c.ct.armSizes >>=
        restF c.hd c.ct names prog) ∧
      checkPcs prog.length c.ct.hints none 0 [] = .ok (lists, []) ∧ prog.length < 2 ^ 32 ∧
      FCore c (lo g) s.data names prog [] lists c.ct.armSizes [] ∧
      (g 50).toNat = c.A.hints.length ∧ (g 51).toNat = areaPtr c.pH c.A.hints.length 8 := by
  obtain ⟨o, names, prog, lists, t, hlead, hcp, hplen, hb, hN, hO, hraw, hrep, hctrl, hgrow, hAW⟩ := hA.p
  obtain ⟨a36, a37, a38, a39, a40, a41, a42, a43, a50, a51⟩ := hAW
  -- The map's keys, `RandomState`'s at `640(%rsp)`.
  have hkey : ∀ k j X, k < 6 → X = 608 + 8 * k → slotW X (.var j) ∈ group.words →
      BitVec.ofNat 64 (fieldOf s.data.dmem c.mapA k) = g j := fun k j X hk hX hw ↦ by
    have hw' := frame_word (A := group) rfl hA hw
    unfold fieldOf SC.mapA
    rw [ProverAsm.Model.End.Repr.addr_add, show slot 608 + 8 * k = slot X by simp only [slot]; omega, hw']
    simp
  have hk4 := hkey 4 48 640 (by decide) rfl (by decide)
  have hk5 := hkey 5 49 648 (by decide) rfl (by decide)
  have hmap : MapHolds c s.data.dmem c.mapA [] := mapHolds_empty hraw (by rw [hk4, hk5]; exact hrep)
  have hhb := hintsBlocks_empty hraw (items_zero hrep)
  have hF : FCore c g s.data names prog [] lists c.ct.armSizes [] :=
    ⟨by rw [hhb, List.append_nil]; exact hb, hN, hO, ⟨a36, a37, a38, a39, a40, a41⟩,
      ⟨hmap, by rw [(raw_fields hraw).2.2.2.1]; exact hgrow, fun h0 ↦ by
        rw [(raw_fields hraw).2.1, hctrl (by rw [← (raw_fields hraw).2.2.1]; exact h0)]⟩,
      ⟨a43, 0, Nat.zero_le _, List.drop_zero.symm, by
        rw [a42, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (by rw [← a42]; exact (g 42).isLt)]⟩⟩
  exact ⟨o, names, prog, lists, hlead, hcp, hplen, FCore.congr (fun j _ hj ↦ lo_lt (by omega)) hF,
    a50, a51⟩

/-- **Phase F's start**: no hint record to `l91`, else the first at `head4`. -/
theorem group_step (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kL91 : ∀ g s, AtS c l91 (PL91 c) g s → Eventually (step1 Host.exe) Q s)
    (kHead4 : ∀ g s, AtS c head4 (PHead4 c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c group (PGroup c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  obtain ⟨o, names, prog, lists, hlead, hcp, hplen, hF, a50, a51⟩ := group_core hA
  have henv : (group.envAt c.k g s.data).vars = g := rfl
  refine At2.walk hp hA wGroup ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- No record: `l91`.
    have h50 : g 50 = BitVec.ofNat 64 0 := by
      have := cond_eqT hc.1
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, henv] at this
      exact this
    have hnil : c.ct.hints = [] := by
      have : c.A.hints.length = 0 := by rw [← a50, h50]; rfl
      exact List.eq_nil_of_length_eq_zero this
    obtain ⟨hok, hlim, hcv⟩ := ckGroup0_l91
    refine kL91 _ s1 (edge_step h rfl hA hF.base hm hpc (B := l91) (P' := PL91 c)
      (σs := σGroup0_l91) (p := 6) (lim := []) hok hlim hcv (fresh2_none (by decide))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      fun hb1 hsame ↦ ?_)
    rw [hnil, hintsAt_nil, pure_bind] at hlead
    refine ⟨o, names, prog, [], lists, c.ct.armSizes, hlead, ?_⟩
    rw [gOf_lo' (by decide) henv]
    exact hF.of_dmem (dmem_nil hsame) hb1
  · -- The first record: `head4`.
    have h50 : g 50 ≠ BitVec.ofNat 64 0 := by
      have := cond_neF hc.1
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, henv] at this
      exact this
    have hne0 : c.A.hints.length ≠ 0 := fun h0 ↦ h50 (by
      apply BitVec.eq_of_toNat_eq
      rw [a50, h0]
      rfl)
    have hne : c.ct.hints ≠ [] := fun h0 ↦ hne0 (by rw [show c.A.hints = c.ct.hints from rfl, h0]; rfl)
    have h61 : gOf σGroup1_head4 (group.envAt c.k g s.data) 61 = BitVec.ofNat 64 (c.pH + 88 * 0) := by
      rw [gOf_some rfl]
      exact first_rec h a51 hne0
    obtain ⟨hok, hlim, hcv⟩ := ckGroup1_head4
    have hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    refine kHead4 _ s1 (edge_step h rfl hA hF.base hm hpc (B := head4) (P' := PHead4 c)
      (σs := σGroup1_head4) (p := 6) (lim := []) hok hlim hcv
      (rec_fresh6 h rfl rfl rfl (by rw [gOf_none rfl, henv]; exact hA.fixed.base_eq)
        (by rw [gOf_none rfl, henv]; exact hA.fixed.regs .rdi)
        (by rw [gOf_none rfl, henv]; exact hA.fixed.regs .rdx) hk (Nat.pos_of_ne_zero hne0) h61)
      (fun q hq ↦ ?_) (fun q hq ↦ by simp [head4, mk] at hq) fun hb1 hsame ↦ ?_)
    · simp only [head4, mk, List.mem_singleton] at hq
      subst hq
      show gOf σGroup1_head4 (group.envAt c.k g s.data) 61 =
        (head4.envAt c.k (gOf σGroup1_head4 (group.envAt c.k g s.data)) s1.data).base 6 +
          BitVec.ofInt 64 0
      rw [Env.base_eq (n := 88) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · refine ⟨o, names, prog, [], lists, c.ct.armSizes, c.ct.hints, hlead, ?_, ?_, hne, ?_⟩
      · rw [gOf_lo' (by decide) henv]
        exact hF.of_dmem (dmem_nil hsame) hb1
      · exact ⟨⟨0, List.drop_zero.symm, h61⟩, hcp, fun _ he ↦ (List.not_mem_nil he).elim, hplen⟩
      · rw [gOf_some rfl]
        exact a50

end

end

end ProverX64V3Clmul.Shim.StartK
