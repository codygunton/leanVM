module

public import ProverX64V3Clmul.Shim.StartK.FGVwS

/-!
# `start`'s phase G: the entries' loop's edges

- `ent_ptr`: the next value count's address, `176(%rsp)` plus RBP;
- `entry5_count`: the value count `ke + j` at `entry5`, loaded from region `6`;
- `entry5_dropS`: fewer values left than the count, `BAD_INPUT` to `dropS`;
- `pushE_entry5`: an entry pushed, more counts left, back at `entry5`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-- A word that is `a` modulo `2 ^ 64` plus `b`'s word: `a + b`'s. -/
theorem add_mod64 {x y : BitVec 64} {a b : Nat} (hx : x.toNat = a % 2 ^ 64)
    (hy : y = BitVec.ofNat 64 b) : x + y = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hx, hy, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_mod]

section
variable [Host] {c : SC}

/-- **The value count `ke + j`'s address**: `176(%rsp)` (ghost `38`) plus `8 j`. -/
theorem ent_ptr {x y : BitVec 64} {ke j : Nat} (hke : ke + j < c.A.entries.length)
    (hx : x.toNat = (areaPtr c.pE c.A.entries.length 8 + 8 * ke) % 2 ^ 64)
    (hy : y = BitVec.ofNat 64 (8 * j)) : x + y = BitVec.ofNat 64 (c.pE + 8 * (ke + j)) := by
  have hne : c.A.entries.length ≠ 0 := by omega
  unfold areaPtr at hx
  rw [ite_eq_right hne] at hx
  rw [add_mod64 hx hy]
  congr 1
  ring

/-- **The value count `ke + j`** at a cut whose region `6` is at it. -/
theorem ent_load (h : SHyp c) {A : Cut2} {g : Nat → BitVec 64} {s : MachineState}
    {todo : List HeapBlock} (hb : SBase c todo s.data) {i : Nat} (hi : i < c.A.entries.length)
    (hb6 : (A.envAt c.k g s.data).base 6 = BitVec.ofNat 64 (c.pE + 8 * i)) :
    (Sym.load 6 0 8).eval (A.envAt c.k g s.data) = BitVec.ofNat 64 c.A.entries[i]! := by
  obtain ⟨hby, hw, -⟩ := ent_word h hi
  simp only [Sym.eval]
  rw [load8, hb6, show (A.envAt c.k g s.data).mem0 = s.data.dmem from rfl, BitVec.add_zero,
    Shim.wordOf_congr fun t ht ↦ hb.2.2.1 _ (hby t ht).1 (hby t ht).2, hw]

/-- `entry5`'s region `6`: `176(%rsp)` plus RBP. -/
theorem entry5_base6 {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c entry5 P g s) :
    (entry5.envAt c.k g s.data).base 6 = g 38 + g 92 := by
  have := hA.m.aliases (.bin .add .W64 (.var 38) (.var 92)) 6 0 (by decide)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero] at this
  exact this.symm

/-- The stream's value counts from its `j`th: the `ke + j`th count first. -/
theorem lensOf_cons {k ke j : Nat} (hj : j < (c.A.streams[k]!).2)
    (hle : ke + (c.A.streams[k]!).2 ≤ c.A.entries.length) :
    lensOf c k ke j = c.A.entries[ke + j]! :: lensOf c k ke (j + 1) := by
  unfold lensOf
  have hlt : j < ((c.A.entries.drop ke).take (c.A.streams[k]!).2).length := by
    simp only [List.length_take, List.length_drop]; omega
  rw [List.drop_eq_getElem_cons hlt]
  congr 1
  simp only [List.getElem_take, List.getElem_drop]
  rw [getElem!_pos c.A.entries (ke + j) (by omega)]

/-- **Fewer values left than the count**: `BAD_INPUT`, to `dropS`. -/
theorem entry5_dropS (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c entry5 (PEntry5 c) g s) {s1 : MachineState}
    (hm : Match (entry5.envAt c.k g s.data) wEntry5.S0 s1.data)
    (hc : (SBool.cmp .ult .W64 (.var 41) (.load 6 0 8)).eval (entry5.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + dropS.i)) :
    AtS c dropS (PDropS c) (gOf σEntry50_dropS (entry5.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, j, es, hk, hidx, hle, hj, hes, hlead, hwk, h87, h92,
    h84, h85, h39, h38, hkv, h41, h40, hNS, h95, h97, h96, h96a, hcap, hbody, hG⟩ := hA.p
  have henv : (entry5.envAt c.k g s.data).vars = g := rfl
  have hi : ke + j < c.A.entries.length := by omega
  have h92' : g 92 = BitVec.ofNat 64 (8 * j) := by
    apply BitVec.eq_of_toNat_eq; rw [h92, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hld := ent_load h hG.base hi (by rw [entry5_base6 hA]; exact ent_ptr hi h38 h92')
  have hlt : c.A.values.length - kv < c.A.entries[ke + j]! := by
    have := condUlt hc
    rw [hld] at this
    simp only [Sym.eval, henv, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at this
    have hw := (ent_word h hi).2.1
    have hlt64 : c.A.entries[ke + j]! < 2 ^ 64 := by rw [← hw]; exact LibcWitness.wordOf_lt _ _
    rw [Nat.mod_eq_of_lt hlt64, h41] at this
    exact this
  have hfail : Leads (start c.hd c.ct) (o ++ []) (fail badInput) := by
    refine hlead.trans fun r ↦ ?_
    rw [show ((c.A.entries.drop ke).take (c.A.streams[k]!).2 |>.drop j) = lensOf c k ke j from rfl,
      lensOf_cons hj hle]
    exact Leads.bind_error (entriesAt_values_bad (by
      show (c.ct.values.drop kv).length < _
      rw [List.length_drop]
      show (c.A.values.map limbWords).length - kv < _
      rw [List.length_map]; exact hlt)) r
  have hk' : ∀ j, j ≠ 29 → j ≠ 41 → gOf σEntry50_dropS (entry5.envAt c.k g s.data) j = g j :=
    fun j a1 a2 ↦ gOf_off henv fun q hq ↦ by
      simp only [σEntry50_dropS, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact a1
      · exact a2
  obtain ⟨hok, hlim, hcv⟩ := ckEntry50_dropS
  refine edge_step h rfl hA hG.base hm hpc (B := dropS) (P' := PDropS c) (σs := σEntry50_dropS)
    (p := 6) hok hlim hcv (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_
  obtain ⟨hG1, hmore⟩ := GCore.edge h rfl hA.fixed hlim (by decide) (by decide) hG hsame hb1
  have hin : innerBlocks s1.data.dmem (g 96) 0 j = innerBlocks s.data.dmem (g 96) 0 j := by
    refine innerBlocks_congr ?_
    have hc95 : (g 95).toNat ≠ 0 := by omega
    have hmem : (BitVec.ofNat 64 (g 96).toNat, 24 * (g 95).toNat) ∈
        vecBlock 1 (g 89).toNat (g 90).toNat ++ innerBlocks s.data.dmem (g 96) 0 j ++
          vecBlock 24 (g 95).toNat (g 96).toNat := by
      refine List.mem_append_right _ ?_
      unfold vecBlock; simp [hc95]
    have := (hmore _ hmem).mono (m := 24 * j) (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hG' := GCore.congr (g' := gOf σEntry50_dropS (entry5.envAt c.k g s.data))
    (fun j h1 h2 ↦ hk' j (by omega) (by omega)) (fun j h1 h2 ↦ hk' j (by omega) (by omega)) hG1
  have e : ∀ j, j = 89 ∨ j = 90 ∨ j = 95 ∨ j = 96 ∨ j = 97 →
      gOf σEntry50_dropS (entry5.envAt c.k g s.data) j = g j := fun j hj ↦
    hk' j (by omega) (by omega)
  unfold PDropS
  rw [e 89 (by omega), e 90 (by omega), e 95 (by omega), e 96 (by omega), e 97 (by omega)]
  refine ⟨⟨o ++ [], badInput, w, ⟨hfail, fun h ↦ absurd h (by decide)⟩, by rw [gOf_some rfl]; rfl, by decide, ?_, hG'.map.tableOk,
    hG'.wit⟩, fun h0 ↦ ?_, by rw [h97, h95]; omega⟩
  · rw [h97, hin, ← List.append_assoc (vecBlock 1 (g 89).toNat (g 90).toNat)]
    exact hG'.base
  · have := hNS.2.2.2.1
    omega


/-- `pushE`'s ghosts after its edge to `entry5`: all but RBP's and region `6`'s. -/
theorem pushE_keep {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g) {j : Nat}
    (h1 : j ≠ 92) (h2 : j ≠ 94) : gOf σPushE0_entry5 env j = g j := by
  show (sv σPushE0_entry5 j).eval env = g j
  unfold sv σPushE0_entry5
  by_cases e87 : j = 87
  · subst e87; rw [← henv]; rfl
  by_cases e40 : j = 40
  · subst e40; rw [← henv]; rfl
  rw [lookup_none (by simp; omega), ← henv]
  rfl

/-- **An entry pushed, more counts left**: back at `entry5` at the next count. -/
theorem pushE_entry5 (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c pushE (PPushE c) g s) {s1 : MachineState}
    (hm : Match (pushE.envAt c.k g s.data) wPushE.S0 s1.data)
    (hc : ((SBool.cmp .eq .W64 (.bin .mul .W64 (.var 87) (.lit 8))
      (.bin .add .W64 (.lit 8) (.var 92))).not).eval (pushE.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + entry5.i)) :
    AtS c entry5 (PEntry5 c) (gOf σPushE0_entry5 (pushE.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, j, es, hlead, hj, hkv, h41, h40, h97, ⟨hk, h84, h85⟩,
    hidx, hle, hes, h87, h92, h39, h38, hNS, h95, h96, h96a, hcap, hbody, hG⟩ := hA.p
  have henv : (pushE.envAt c.k g s.data).vars = g := rfl
  set n := (c.A.streams[k]!).2 with hnd
  have hne := condNe hc
  have h92' : g 92 = BitVec.ofNat 64 (8 * j) := by
    apply BitVec.eq_of_toNat_eq; rw [h92, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h8j : BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 92) = BitVec.ofNat 64 (8 * (j + 1)) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h92', ← BitVec.ofNat_add]
    congr 1; ring
  have hj1 : j + 1 < n := by
    refine Nat.lt_of_le_of_ne hj fun he ↦ hne ?_
    show BinOp.apply .mul .W64 (g 87) (BitVec.ofNat 64 8) =
      BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 92)
    rw [h8j]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, h87, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← he]
    congr 1
    rw [show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide)]
    ring
  have hi : ke + (j + 1) < c.A.entries.length := by omega
  have g92 : gOf σPushE0_entry5 (pushE.envAt c.k g s.data) 92 = BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [gOf_some rfl]; exact h8j
  have g94 : gOf σPushE0_entry5 (pushE.envAt c.k g s.data) 94 =
      BitVec.ofNat 64 (c.pE + 8 * (ke + (j + 1))) := by
    rw [gOf_some rfl]
    show BinOp.apply .add .W64 (g 38) (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 92)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show BitVec.ofNat 64 8 + g 92 = BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 92) by
      simp only [BinOp.apply, low_W64, ext_W64]]
    exact ent_ptr hi h38 h8j
  have hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hend := (ent_word h hi).2.2
  obtain ⟨hok, hlim, hcv⟩ := ckPushE0_entry5
  refine edge_step h rfl hA hG.base hm hpc (B := entry5) (P' := PEntry5 c) (σs := σPushE0_entry5)
    (p := 6) hok hlim hcv
    (area_fresh6 h (j := 94) (n := 8) rfl rfl rfl
      (by rw [pushE_keep henv (by decide) (by decide)]; exact hA.fixed.base_eq)
      (by rw [pushE_keep henv (by decide) (by decide)]; exact hA.fixed.regs .rdi)
      (by rw [pushE_keep henv (by decide) (by decide)]; exact hA.fixed.regs .rdx) hk1 (by decide)
      (by unfold NoWrap; rw [g94, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      fun t ht ↦ by rw [g94]; exact (ent_word h hi).1 t ht)
    (fun q hq ↦ ?_) (fun q hq ↦ by simp [entry5, mk] at hq) fun hb1 hsame ↦ ?_
  · simp only [entry5, mk, List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (gOf σPushE0_entry5 (pushE.envAt c.k g s.data) 38)
        (gOf σPushE0_entry5 (pushE.envAt c.k g s.data) 92) = _ + BitVec.ofInt 64 0
    rw [Env.base_eq (n := 8) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · have hdm := dmem_nil hsame
    have hG' := GCore.congr (g' := gOf σPushE0_entry5 (pushE.envAt c.k g s.data))
      (fun i h1 h2 ↦ pushE_keep henv (by omega) (by omega))
      (fun i h1 h2 ↦ pushE_keep henv (by omega) (by omega)) (hG.of_dmem hdm hb1)
    have e : ∀ i, i ≠ 92 → i ≠ 94 → gOf σPushE0_entry5 (pushE.envAt c.k g s.data) i = g i :=
      fun i h1 h2 ↦ pushE_keep henv h1 h2
    have hlead' := hlead.2
    rw [← hdm] at hNS hbody
    refine ⟨o, names, prog, byPc, w, k, ke, kv, j + 1, es, hk, hidx, hle, hj1, hes, hlead', hlead.1,
      ?_, ?_, ?_, ?_, ?_, ?_, hkv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcap, ?_, ?_⟩
    · rw [e 87 (by decide) (by decide)]; exact h87
    · rw [g92, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [e 84 (by decide) (by decide)]; exact h84
    · rw [e 85 (by decide) (by decide)]; exact h85
    · rw [e 39 (by decide) (by decide)]; exact h39
    · rw [e 38 (by decide) (by decide)]; exact h38
    · rw [e 41 (by decide) (by decide)]; exact h41
    · rw [e 40 (by decide) (by decide)]; exact h40
    · rw [e 89 (by decide) (by decide), e 90 (by decide) (by decide), e 91 (by decide) (by decide)]
      exact hNS
    · rw [e 95 (by decide) (by decide)]; exact h95
    · rw [e 97 (by decide) (by decide)]; exact h97
    · rw [e 96 (by decide) (by decide)]; exact h96
    · rw [e 96 (by decide) (by decide)]; exact h96a
    · rw [e 95 (by decide) (by decide), e 96 (by decide) (by decide)]; exact hbody
    · rw [e 89 (by decide) (by decide), e 90 (by decide) (by decide), e 95 (by decide) (by decide),
        e 96 (by decide) (by decide), ← h97, hdm]
      exact hG'

end

end

end ProverX64V3Clmul.Shim.StartK
