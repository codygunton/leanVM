module

public import ProverX64V3Clmul.Shim.StartK.FGSoLeaves

/-!
# `start`'s phase G: after the stream's `vec_with` (`vwS`)

`ALLOC_FAILED` to `err639` (the name's `String` to drop); else the stream's `Vec<Vec<F192>>`
copied to `264(%rsp)` (the 12-byte copy at `28(%rsp)`), at `sVec`; a stream with value counts: the
entries' loop's head `entry5` at the first count (region `6`). The stream with no value count
pushes it at once (`Shim/StartK/FGPushS.lean`).

- `sVec_copyWords`: the words `sVecS` lacks;
- `vwS_err639`, `vwS_sVec`: the two leaves; `sVec_entry5`: a stream with value counts.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

section
variable [Host] {c : SC}

/-- The value counts left hold the stream's: `n ≤ (entries.drop ke).length`. -/
theorem vwS_room {ke n : Nat} (h : ke + n ≤ c.A.entries.length) : n ≤ (c.A.entries.drop ke).length := by
  rw [List.length_drop]; omega

/-- **The stream's `vec_with`'s `ALLOC_FAILED`**: to `err639`. -/
theorem vwS_err639 (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c vwS (PVwS c) g s) {s1 : MachineState}
    (hm : Match (vwS.envAt c.k g s.data) wVwS.S0 s1.data)
    (hc : (SBool.cmp .eq .W64 (.var 69) (.lit 18446744073709551615)).eval
      (vwS.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + err639.i)) :
    AtS c err639 (PErr639 c) (gOf σVwS0_err639 (vwS.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hlead, ⟨hk, -, -⟩, hidx, -, hle, -, -, -, -, -, hNS,
    hbr⟩ := hA.p
  have henv : (vwS.envAt c.k g s.data).vars = g := rfl
  have h69 : g 69 = BitVec.ofNat 64 18446744073709551615 := cond_eqT hc
  obtain ⟨⟨-, hby, hrf⟩, hG⟩ : AllocFailedAt c g s.data 69 ∧
      GCore c g s.data names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat) := by
    rcases hbr with hr | ⟨⟨hn, -, -, -, hcap⟩, -⟩
    · exact hr
    · have hx : (g 69).toNat = 18446744073709551615 := by rw [h69, BitVec.toNat_ofNat]
      rw [hx] at hn
      rw [← hn] at hcap
      exact absurd hcap (by decide)
  have hfail : Leads (start c.hd c.ct) (o ++ [true, false]) (fail allocFailed) :=
    hlead.2.trans fun r ↦ by
      rw [streams_drop hk]
      exact Leads.bind_error (streamsAt_stream_fail hidx (vwS_room hle)) r
  have h70 : (g 70).toNat = ProverAsm.Runtime.wordOf s.data.dmem (c.base + BitVec.ofNat 64 32) 8 :=
    (frame_word (A := vwS) rfl hA (X := 24) (j := 70) (by decide)).symm
  have hst : ProverAsm.Runtime.wordOf s.data.dmem (c.base + BitVec.ofNat 64 32) 8 % 2 ^ 32 = 4 := by
    refine status_alloc ?_
    rw [show c.base + BitVec.ofNat 64 32 = c.base + BitVec.ofNat 64 24 + 8#64 by
      simp only [ProverAsm.Model.End.Repr.addr_add]]
    exact hby
  obtain ⟨hok, hlim, hcv⟩ := ckVwS0_err639
  refine edge_step h rfl hA hG.base hm hpc (B := err639) (P' := PErr639 c)
    (σs := σVwS0_err639) (p := 6) (lim := []) hok hlim hcv (fresh2_none (by decide))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 hsame ↦ ?_
  have hG1 := (GCore.edge h rfl hA.fixed hlim (by decide) (by decide) hG hsame hb1).1
  have hk' : ∀ j, j ≠ 29 → gOf σVwS0_err639 (vwS.envAt c.k g s.data) j = g j := fun j hj ↦
    gOf_off henv fun q hq ↦ by
      simp only [σVwS0_err639, List.mem_singleton] at hq; subst hq; exact hj
  have hG' := GCore.congr (g' := gOf σVwS0_err639 (vwS.envAt c.k g s.data))
    (fun j h1 h2 ↦ hk' j (by omega)) (fun j h1 h2 ↦ hk' j (by omega)) hG1
  refine ⟨⟨o ++ [true, false], allocFailed, w, ⟨hfail, fun _ ↦ hrf⟩, ?_, by decide, ?_, hG'.map.tableOk, hG'.wit⟩, ?_⟩
  · rw [gOf_some rfl]
    show (Sym.bytesOf (g 70) 0 4).toNat = _
    rw [bytesOf04, h70, hst]
    rfl
  · rw [hk' 89 (by decide), hk' 90 (by decide)]; exact hG'.base
  · rw [hk' 89 (by decide), hk' 90 (by decide)]; exact fun _ ↦ hNS.2.2.2.1

/-- The words `sVecS` lacks: the stream's pointer and length. -/
theorem sVec_copyWords : ∀ w ∈ sVec.words, w ∉ sVecS.words →
    w = slotW 272 (.var 96) ∨ w = slotW 280 (.var 97) := by
  decide

/-- **Value count `ke`'s address**, the first of the stream's. -/
theorem ent_addr {x : BitVec 64} {ke : Nat} (hke : ke < c.A.entries.length)
    (hx : x.toNat = (areaPtr c.pE c.A.entries.length 8 + 8 * ke) % 2 ^ 64) :
    x = BitVec.ofNat 64 (c.pE + 8 * ke) := by
  have hne : c.A.entries.length ≠ 0 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [hx, BitVec.toNat_ofNat]
  unfold areaPtr
  rw [ite_eq_right hne]

/-- **The stream's `vec_with` granted**: its `Vec` copied to `264(%rsp)`, at `sVec`. -/
theorem vwS_sVec (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c vwS (PVwS c) g s) {s1 : MachineState}
    (hm : Match (vwS.envAt c.k g s.data) wVwS.S1 s1.data)
    (hc : (SBool.cmp .eq .W64 (.var 69) (.lit 18446744073709551615)).eval
      (vwS.envAt c.k g s.data) = false)
    (hpc : s1.pc = Host.addrOf (c.k + sVec.i)) :
    AtS c sVec (PSVec c) (gOf σVwS1_sVec (vwS.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hlead, ⟨hk, h84, h85⟩, hidx, h87, hle, h39, h38, hkv,
    h41, h40, hNS, hbr⟩ := hA.p
  have henv : (vwS.envAt c.k g s.data).vars = g := rfl
  have h69 : g 69 ≠ BitVec.ofNat 64 18446744073709551615 := cond_neF hc
  obtain ⟨⟨n69, h71, h70, h70a, hcap⟩, hG⟩ : NewVecAt g 24 (c.A.streams[k]!).2 ∧
      GCore c g s.data names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat ++
        vecBlock 24 (g 69).toNat (g 70).toNat) := by
    rcases hbr with ⟨⟨he, -⟩, -⟩ | hr
    · exact absurd he h69
    · exact hr
  have hk' : ∀ j, j ≠ 95 → j ≠ 96 → j ≠ 97 → (gOf σVwS1_sVec (vwS.envAt c.k g s.data)) j = g j := fun j a3 a4 a5 ↦ by
    show (sv σVwS1_sVec j).eval _ = g j
    unfold sv σVwS1_sVec
    by_cases e87 : j = 87
    · subst e87; rfl
    rw [lookup_none (by simp; omega)]
    rfl
  have g95 : (gOf σVwS1_sVec (vwS.envAt c.k g s.data)) 95 = g 69 := by rw [gOf_some rfl]; rfl
  have g96 : (gOf σVwS1_sVec (vwS.envAt c.k g s.data)) 96 = g 70 := by rw [gOf_some rfl]; rfl
  have g97 : (gOf σVwS1_sVec (vwS.envAt c.k g s.data)) 97 = g 71 := by rw [gOf_some rfl]; rfl
  obtain ⟨hok, hlim, hcv⟩ := ckVwS1_sVec
  have hA4 := edge_step h rfl hA hG.base hm hpc (B := sVecS) (P' := PSVec c)
    (σs := σVwS1_sVec) (p := 6) hok hlim hcv (fresh2_none (by decide))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 hsame ↦ ?_
  · -- The two words of the copy, from its bytes.
    have hb0 : (sVecS.envAt c.k (gOf σVwS1_sVec (vwS.envAt c.k g s.data)) s1.data).base 0 = c.base :=
      Env.base_eq (base0 rfl hA4.fixed s1.data _)
    obtain ⟨hlo, hhi⟩ := copy12_of_match hm (base0 rfl hA.fixed s.data _) (by decide) cpVwS1
    refine hA4.reshape (ws := sVec.words) (al := sVec.aliases) (fun w hw j hj ↦ ?_)
      (fun _ hq ↦ (List.not_mem_nil hq).elim) hA4.p
    by_cases hw4 : w ∈ sVecS.words
    · exact hA4.m.known w hw4 j hj
    · rcases sVec_copyWords w hw hw4 with rfl | rfl
      · show s1.data.dmem.get? ((sVecS.envAt c.k _ s1.data).base 0 + BitVec.ofNat 64 (280 + j)) = _
        rw [hb0]
        exact hlo j hj
      · show s1.data.dmem.get? ((sVecS.envAt c.k _ s1.data).base 0 + BitVec.ofNat 64 (288 + j)) = _
        rw [hb0]
        exact hhi j hj
  · -- `sVec`'s facts.
    obtain ⟨hG1, hmore⟩ := GCore.edge h rfl hA.fixed hlim (by decide) (by decide) hG hsame hb1
    have hG' := GCore.congr (g' := (gOf σVwS1_sVec (vwS.envAt c.k g s.data)))
      (fun j h1 h2 ↦ hk' j (by omega) (by omega) (by omega))
      (fun j h1 h2 ↦ hk' j (by omega) (by omega) (by omega)) hG1
    have hNS1 : NameStr s1.data.dmem (g 89).toNat (g 90).toNat (g 91).toNat
        names[(c.A.streams[k]!).1]! := by
      refine hNS.frame fun t ht ↦ ?_
      have hcap0 : (g 89).toNat ≠ 0 := by have := hNS.1; omega
      refine hmore (BitVec.ofNat 64 (g 90).toNat, 1 * (g 89).toNat) ?_ t (by have := hNS.1; omega)
      refine List.mem_append_left _ ?_
      unfold vecBlock; simp [hcap0]
    have hlead' : LE c (o ++ [true, true]) names prog byPc w k ke [] (lensOf c k ke 0) kv := by
      refine ⟨hlead.1, hlead.2.trans fun r ↦ ?_⟩
      have e : c.A.entries.drop (ke + (c.A.streams[k]!).2) =
          (c.A.entries.drop ke).drop (c.A.streams[k]!).2 := by simp [List.drop_drop]
      unfold lensOf
      rw [streams_drop hk, List.drop_zero, e, getElem!_pos names _ hidx]
      exact Leads.bind_left (streamsAt_reserve hidx (vwS_room hle)) r
    refine ⟨o ++ [true, true], names, prog, byPc, w, k, ke, kv, hlead', ⟨hk, ?_, ?_⟩, hidx, ?_, hle,
      ?_, ?_, hkv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcap, ?_⟩
    · rw [hk' 84 (by decide) (by decide) (by decide)]; exact h84
    · rw [hk' 85 (by decide) (by decide) (by decide)]; exact h85
    · rw [hk' 87 (by decide) (by decide) (by decide)]; exact h87
    · rw [hk' 39 (by decide) (by decide) (by decide)]; exact h39
    · rw [hk' 38 (by decide) (by decide) (by decide)]; exact h38
    · rw [hk' 41 (by decide) (by decide) (by decide)]; exact h41
    · rw [hk' 40 (by decide) (by decide) (by decide)]; exact h40
    · rw [hk' 89 (by decide) (by decide) (by decide), hk' 90 (by decide) (by decide) (by decide),
        hk' 91 (by decide) (by decide) (by decide)]
      exact hNS1
    · rw [g95]; exact n69
    · rw [g97, h71]; rfl
    · rw [g96]; exact h70
    · rw [g96]; exact h70a
    · rw [hk' 89 (by decide) (by decide) (by decide), hk' 90 (by decide) (by decide) (by decide),
        g95, g96]
      exact hG'

/-- **A stream with value counts**: the entries' loop's head `entry5` at its first count. -/
theorem sVec_entry5 (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c sVec (PSVec c) g s) {s1 : MachineState}
    (hm : Match (sVec.envAt c.k g s.data) wSVec.S1 s1.data)
    (hc0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 87) (.var 87)) (.lit 0)).eval
      (sVec.envAt c.k g s.data) = false)
    (hpc : s1.pc = Host.addrOf (c.k + entry5.i)) :
    AtS c entry5 (PEntry5 c) (gOf σSVec1_entry5 (sVec.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hlead, ⟨hk, h84, h85⟩, hidx, h87, hle, h39, h38, hkv,
    h41, h40, hNS, h95, h97, h96, h96a, hcap, hG⟩ := hA.p
  have henv : (sVec.envAt c.k g s.data).vars = g := rfl
  have hn0 : (c.A.streams[k]!).2 ≠ 0 := fun h0 ↦ by
    have := (and_self_eq0 hc0).mp (BitVec.eq_of_toNat_eq (by
      show (g 87).toNat = _
      rw [h87, h0]; rfl))
    cases this
  have hke : ke < c.A.entries.length := by omega
  have hk' : ∀ j, j ≠ 92 → j ≠ 94 → (gOf σSVec1_entry5 (sVec.envAt c.k g s.data)) j = g j := fun j a1 a2 ↦ by
    show (sv σSVec1_entry5 j).eval _ = g j
    unfold sv σSVec1_entry5
    by_cases e87 : j = 87
    · subst e87; rfl
    by_cases e40 : j = 40
    · subst e40; rfl
    rw [lookup_none (by simp; omega)]
    rfl
  have g92 : (gOf σSVec1_entry5 (sVec.envAt c.k g s.data)) 92 = BitVec.ofNat 64 0 := by rw [gOf_some rfl]; rfl
  have g94 : (gOf σSVec1_entry5 (sVec.envAt c.k g s.data)) 94 = BitVec.ofNat 64 (c.pE + 8 * ke) := by
    rw [gOf_some rfl]; exact ent_addr hke h38
  have hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hend := (ent_word h hke).2.2
  obtain ⟨hok, hlim, hcv⟩ := ckSVec1_entry5
  refine edge_step h rfl hA hG.base hm hpc (B := entry5) (P' := PEntry5 c)
    (σs := σSVec1_entry5) (p := 6) hok hlim hcv
    (area_fresh6 h (j := 94) (n := 8) rfl rfl rfl
      (by rw [hk' 17 (by decide) (by decide)]; exact hA.fixed.base_eq)
      (by rw [hk' 5 (by decide) (by decide)]; exact hA.fixed.regs .rdi)
      (by rw [hk' 3 (by decide) (by decide)]; exact hA.fixed.regs .rdx) hk1 (by decide)
      (by rw [g94]; unfold NoWrap; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      fun t ht ↦ by rw [g94]; exact (ent_word h hke).1 t ht)
    (fun q hq ↦ ?_) (fun q hq ↦ by simp [entry5, mk] at hq) fun hb1 hsame ↦ ?_
  · simp only [entry5, mk, List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 ((gOf σSVec1_entry5 (sVec.envAt c.k g s.data)) 38) ((gOf σSVec1_entry5 (sVec.envAt c.k g s.data)) 92) = (entry5.envAt c.k (gOf σSVec1_entry5 (sVec.envAt c.k g s.data)) s1.data).base 6 + BitVec.ofInt 64 0
    rw [Env.base_eq (n := 8) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, g92,
      hk' 38 (by decide) (by decide), g94, ent_addr hke h38]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_zero]
  · have hdm := dmem_nil hsame
    have hG' := GCore.congr (g' := (gOf σSVec1_entry5 (sVec.envAt c.k g s.data))) (fun j h1 h2 ↦ hk' j (by omega) (by omega))
      (fun j h1 h2 ↦ hk' j (by omega) (by omega)) (hG.of_dmem hdm hb1)
    rw [← hdm] at hNS
    have e : ∀ j, j ≠ 92 → j ≠ 94 → (gOf σSVec1_entry5 (sVec.envAt c.k g s.data)) j = g j := hk'
    refine ⟨o, names, prog, byPc, w, k, ke, kv, 0, [], hk, hidx, hle, Nat.pos_of_ne_zero hn0, rfl,
      hlead.2, hlead.1, ?_, ?_, ?_, ?_, ?_, ?_, hkv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcap, ?_, ?_⟩
    · rw [e 87 (by decide) (by decide)]; exact h87
    · rw [g92]; rfl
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
    · rw [e 95 (by decide) (by decide), e 96 (by decide) (by decide)]
      exact ⟨Nat.zero_le _, by rw [h95]; omega,
        fun h0 ↦ h96 (BitVec.eq_of_toNat_eq (by simpa using h0)), h96a,
        fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    · have e0 : innerBlocks s1.data.dmem ((gOf σSVec1_entry5 (sVec.envAt c.k g s.data)) 96) 0 0 = [] := rfl
      rw [e0, List.append_nil, e 89 (by decide) (by decide), e 90 (by decide) (by decide),
        e 95 (by decide) (by decide), e 96 (by decide) (by decide)]
      exact hG'

end

end

end ProverX64V3Clmul.Shim.StartK
