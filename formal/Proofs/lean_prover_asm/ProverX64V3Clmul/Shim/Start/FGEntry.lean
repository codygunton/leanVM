module

public import ProverX64V3Clmul.Shim.Start.FGVwS

/-!
# `start`'s phase G: the entries' loop's edges

- `ent_ptr`: the next value count's address, `176(%rsp)` plus RBP;
- `entry5_count`: the value count `ke + j` at `entry5`, loaded from region `6`;
- `entry5_dropS`: fewer values left than the count, `BAD_INPUT` to `dropS`;
- `pushE_entry5`: an entry pushed, more counts left, back at `entry5`.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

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
  refine ⟨⟨o ++ [], badInput, w, hfail, by rw [gOf_some rfl]; rfl, by decide, ?_, hG'.map.tableOk,
    hG'.wit⟩, fun h0 ↦ ?_, by rw [h97, h95]; omega⟩
  · rw [h97, hin, ← List.append_assoc (vecBlock 1 (g 89).toNat (g 90).toNat)]
    exact hG'.base
  · have := hNS.2.2.2.1 h0
    omega

end

end

end ProverX64V3Clmul.Shim.Start
