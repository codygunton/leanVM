module

public import ProverX64V3Clmul.Shim.Start.FGSo
public import ProverX64V3Clmul.Shim.Start.FGFail

/-!
# `start`'s phase G: after `string_of` (`so`)

`string_of`'s `ALLOC_FAILED` to `errWit`; the name's `String` with more value counts asked for than
are left, `BAD_INPUT` (its buffer to free at `freeName`, or none, `errWit`); else the stream's
`vec_with::<Vec<F192>>` of the counts' count (`vwS`).

- `GCore.edge`: phase G's facts after a leaf that writes the frame off the map's header;
- `NameStr.frame`: a name's `String` in memory that agrees on its bytes;
- `so_errWit`, `so_freeName`, `so_errWit0`, `so_vwS`: the four leaves.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-- **A name's `String` in memory that agrees on its bytes.** -/
theorem NameStr.frame {d d' : DataMem} {cap p len : Nat} {s : String} (h : NameStr d cap p len s)
    (hag : AgreeAt d d' (BitVec.ofNat 64 p) s.toUTF8.size) : NameStr d' cap p len s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun t ht ↦ ?_⟩
  rw [hag t (by simpa [ByteArray.length_toList] using ht)]
  exact h5 t ht

section
variable [Host] {c : SC}

/-- **Phase G's facts after a leaf** whose writes are in the frame, off the hint map's header. -/
theorem GCore.edge (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g G : Nat → BitVec 64}
    {s s1 : MachineState} (hfx : Fixed c.m0 fsz g) {lim : List (Nat × Nat × Nat)}
    (hlim : limOk A lim = true) (h0 : ∀ q ∈ lim, q.1 = 0)
    (hmap : ∀ q ∈ lim, q.2.2 ≤ 616 ∨ 664 ≤ q.2.1) {names : List String} {prog : List Op}
    {byPc : List (Nat × List RHint)} {w : List (String × List (List E))} {more : List HeapBlock}
    (hG : GCore c G s.data names prog byPc w more)
    (hsame : ∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → s1.data.dmem.get? a = s.data.dmem.get? a)
    (hb1 : SBase c (nameOpBlocks G ++ hintsBlocks s.data.dmem c.mapA ++
      wBlocks s.data.dmem (G 53).toNat (G 54).toNat (G 52).toNat ++ more) s1.data) :
    GCore c G s1.data names prog byPc w more ∧ (∀ b ∈ more, AgreeAt s.data.dmem s1.data.dmem b.1 b.2) := by
  obtain ⟨-, ⟨σ, -, ht, -⟩, -, -, -⟩ := hG.base
  have hag : ∀ b ∈ nameOpBlocks G ++ hintsBlocks s.data.dmem c.mapA ++
      wBlocks s.data.dmem (G 53).toNat (G 54).toNat (G 52).toNat ++ more,
      AgreeAt s.data.dmem s1.data.dmem b.1 b.2 := fun b hb i hi ↦
    hsame _ (fresh_not_lim h hrs hfx hlim ((ht.2 b hb).2.1 i hi))
  refine ⟨(GCore.frame hG (fun b hb ↦ hag b (List.mem_append_left _ hb)) (fun i hi ↦ ?_) hb1).1,
    fun b hb ↦ hag b (List.mem_append_right _ hb)⟩
  show s1.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
    s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
  rw [ProverAsm.Model.End.Repr.addr_add]
  exact hsame _ (frame_not_lim h hrs hfx h0 (by simp only [slot, fsz]; omega) fun q hq ↦ by
    rcases hmap q hq with h' | h' <;> simp only [slot] <;> omega)

/-- `so`'s ghosts after an edge that keeps `30` to `35` and `52` to `54`. -/
theorem so_keep {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g)
    (hσ : σ.all (fun q ↦ decide (q.1 < 30) || decide (q.1 = q.1 ∧ 84 ≤ q.1)) = true) {j : Nat}
    (hj : 30 ≤ j ∧ j < 36 ∨ 52 ≤ j ∧ j < 55) : gOf σ env j = g j :=
  gOf_off henv fun q hq ↦ by
    have := List.all_eq_true.mp hσ q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    omega

/-- The name's `String` is not `ALLOC_FAILED`: its capacity below `2 ^ 63`. -/
theorem so_name {g : Nat → BitVec 64} {d : MachineData} {names : List String} {prog : List Op}
    {byPc : List (Nat × List RHint)} {w : List (String × List (List E))} {s : String}
    (hbr : ((g 89).toNat = 2 ^ 64 - 1 ∧ (g 90).toNat % 2 ^ 32 = allocFailed ∧
        GCore c g d names prog byPc w []) ∨
      (NameStr d.dmem (g 89).toNat (g 90).toNat (g 91).toNat s ∧
        GCore c g d names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat)))
    (hne : g 89 ≠ BitVec.ofNat 64 18446744073709551615) :
    NameStr d.dmem (g 89).toNat (g 90).toNat (g 91).toNat s ∧
      GCore c g d names prog byPc w (vecBlock 1 (g 89).toNat (g 90).toNat) := by
  rcases hbr with ⟨h1, -⟩ | hr
  · exact absurd (BitVec.eq_of_toNat_eq (by rw [h1]; rfl)) hne
  · exact hr

/-- **`string_of`'s `ALLOC_FAILED`**: to `errWit`. -/
theorem so_errWit (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c so (PSo c) g s) {s1 : MachineState}
    (hm : Match (so.envAt c.k g s.data) wSo.S0 s1.data)
    (hc : (SBool.cmp .eq .W64 (.var 89) (.lit 18446744073709551615)).eval
      (so.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + errWit.i)) :
    AtS c errWit (PErrWit c) (gOf σSo0_errWit (so.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hlead, ⟨hk, -, -⟩, -, hidx, -, hbr⟩ := hA.p
  have henv : (so.envAt c.k g s.data).vars = g := rfl
  have h89 : g 89 = BitVec.ofNat 64 18446744073709551615 := cond_eqT hc
  obtain ⟨-, h90, hG⟩ : (g 89).toNat = 2 ^ 64 - 1 ∧ (g 90).toNat % 2 ^ 32 = allocFailed ∧
      GCore c g s.data names prog byPc w [] := by
    rcases hbr with hr | ⟨⟨hcap, -, hlt, -⟩, -⟩
    · exact hr
    · have hx : (g 89).toNat = 18446744073709551615 := by rw [h89, BitVec.toNat_ofNat]
      have : (18446744073709551615 : Nat) < 2 ^ 63 := by rw [← hx, hcap]; exact hlt
      exact absurd this (by decide)
  have hfail : Leads (start c.hd c.ct) (o ++ [false]) (fail allocFailed) :=
    hlead.trans fun r ↦ by
      rw [streams_drop hk]
      exact Leads.bind_error (streamsAt_name_fail hidx) r
  obtain ⟨hok, hlim, hcv⟩ := ckSo0_errWit
  refine errWit_of_gfail (edge_step h rfl hA hG.base hm hpc (B := errWit)
    (P' := fun g d ↦ GFail c g d []) (σs := σSo0_errWit) (p := 6) hok hlim hcv
    (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_)
  have hG1 := (GCore.edge h rfl hA.fixed hlim (by decide) (by decide) hG hsame hb1).1
  have hG' := GCore.congr (g' := gOf σSo0_errWit (so.envAt c.k g s.data))
    (fun j h1 h2 ↦ so_keep henv (by decide) (.inl ⟨h1, h2⟩))
    (fun j h1 h2 ↦ so_keep henv (by decide) (.inr ⟨h1, h2⟩)) hG1
  refine ⟨o ++ [false], allocFailed, w, hfail, ?_, by decide, hG'.base, hG'.map.tableOk, hG'.wit⟩
  rw [gOf_some rfl]
  show (Sym.bytesOf (g 90) 0 4).toNat = _
  rw [bytesOf04, h90]

/-- `BAD_INPUT` on more value counts asked for than are left. -/
theorem so_bad {o : List Bool} {names : List String} {prog : List Op}
    {byPc : List (Nat × List RHint)} {w : List (String × List (List E))} {k ke kv : Nat}
    (hlead : LS c o names prog byPc w k ke kv) (hk : k < c.A.streams.length)
    (hidx : (c.A.streams[k]!).1 < names.length)
    (hn : c.A.entries.length - ke < (c.A.streams[k]!).2) :
    Leads (start c.hd c.ct) (o ++ [true]) (fail badInput) :=
  hlead.trans fun r ↦ by
    rw [streams_drop hk]
    exact Leads.bind_error (streamsAt_entries_bad hidx (by rw [List.length_drop]; exact hn)) r

/-- The counts left below the stream's count, from the leaf's condition. -/
theorem so_lt {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g)
    (hc : (SBool.cmp .ult .W64 (.var 39) (.var 87)).eval env = true) : (g 39).toNat < (g 87).toNat := by
  have := condUlt hc
  simp only [Sym.eval, henv, BitVec.ult, decide_eq_true_eq] at this
  exact this

/-- **More value counts than are left, the name's buffer to free**: `freeName`. -/
theorem so_freeName (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c so (PSo c) g s) {s1 : MachineState}
    (hm : Match (so.envAt c.k g s.data) wSo.S1 s1.data)
    (hc0 : ((SBool.cmp .eq .W64 (.var 89) (.lit 0)).not).eval (so.envAt c.k g s.data) = true)
    (hc1 : (SBool.cmp .ult .W64 (.var 39) (.var 87)).eval (so.envAt c.k g s.data) = true)
    (hc2 : (SBool.cmp .eq .W64 (.var 89) (.lit 18446744073709551615)).eval
      (so.envAt c.k g s.data) = false)
    (hpc : s1.pc = Host.addrOf (c.k + freeName.i)) :
    AtS c freeName (PFreeName c) (gOf σSo1_freeName (so.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hlead, ⟨hk, -, -⟩, ⟨-, -, l3, -⟩, hidx, h87, hbr⟩ := hA.p
  have henv : (so.envAt c.k g s.data).vars = g := rfl
  obtain ⟨-, hG⟩ := so_name hbr (cond_neF hc2)
  have h89 : g 89 ≠ BitVec.ofNat 64 0 := condNe hc0
  have hfail := so_bad hlead hk hidx (by have := so_lt henv hc1; omega)
  have hk' : ∀ j, j ≠ 29 → gOf σSo1_freeName (so.envAt c.k g s.data) j = g j := fun j hj ↦ by
    show (sv σSo1_freeName j).eval _ = g j
    unfold sv σSo1_freeName
    by_cases e89 : j = 89
    · subst e89; rfl
    by_cases e90 : j = 90
    · subst e90; rfl
    rw [lookup_none (by simp; omega)]
    rfl
  obtain ⟨hok, hlim, hcv⟩ := ckSo1_freeName
  refine edge_step h rfl hA hG.base hm hpc (B := freeName) (P' := PFreeName c)
    (σs := σSo1_freeName) (p := 6) hok hlim hcv (fresh2_none (by decide))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 hsame ↦ ?_
  have hG1 := (GCore.edge h rfl hA.fixed hlim (by decide) (by decide) hG hsame hb1).1
  have hG' := GCore.congr (g' := gOf σSo1_freeName (so.envAt c.k g s.data))
    (fun j h1 h2 ↦ hk' j (by omega)) (fun j h1 h2 ↦ hk' j (by omega)) hG1
  refine ⟨⟨o ++ [true], badInput, w, hfail, by rw [gOf_some rfl]; rfl, by decide, ?_, hG'.map.tableOk,
    hG'.wit⟩, ?_⟩
  · rw [hk' 89 (by decide), hk' 90 (by decide)]; exact hG'.base
  · rw [hk' 89 (by decide)]
    exact fun h0 ↦ h89 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))

/-- **More value counts than are left, no name buffer**: `errWit`. -/
theorem so_errWit0 (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c so (PSo c) g s) {s1 : MachineState}
    (hm : Match (so.envAt c.k g s.data) wSo.S1 s1.data)
    (hc0 : ((SBool.cmp .eq .W64 (.var 89) (.lit 0)).not).eval (so.envAt c.k g s.data) = false)
    (hc1 : (SBool.cmp .ult .W64 (.var 39) (.var 87)).eval (so.envAt c.k g s.data) = true)
    (hc2 : (SBool.cmp .eq .W64 (.var 89) (.lit 18446744073709551615)).eval
      (so.envAt c.k g s.data) = false)
    (hpc : s1.pc = Host.addrOf (c.k + errWit.i)) :
    AtS c errWit (PErrWit c) (gOf σSo1_errWit (so.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hlead, ⟨hk, -, -⟩, ⟨-, -, l3, -⟩, hidx, h87, hbr⟩ := hA.p
  have henv : (so.envAt c.k g s.data).vars = g := rfl
  obtain ⟨-, hG⟩ := so_name hbr (cond_neF hc2)
  have h89 : g 89 = 0#64 := condEq hc0
  rw [h89, vecBlock_zero rfl] at hG
  have hfail := so_bad hlead hk hidx (by have := so_lt henv hc1; omega)
  obtain ⟨hok, hlim, hcv⟩ := ckSo1_errWit
  refine errWit_of_gfail (edge_step h rfl hA hG.base hm hpc (B := errWit)
    (P' := fun g d ↦ GFail c g d []) (σs := σSo1_errWit) (p := 6) hok hlim hcv
    (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_)
  have hG1 := (GCore.edge h rfl hA.fixed hlim (by decide) (by decide) hG hsame hb1).1
  have hG' := GCore.congr (g' := gOf σSo1_errWit (so.envAt c.k g s.data))
    (fun j h1 h2 ↦ so_keep henv (by decide) (.inl ⟨h1, h2⟩))
    (fun j h1 h2 ↦ so_keep henv (by decide) (.inr ⟨h1, h2⟩)) hG1
  exact ⟨o ++ [true], badInput, w, hfail, by rw [gOf_some rfl]; rfl, by decide, hG'.base,
    hG'.map.tableOk, hG'.wit⟩

end

end

end ProverX64V3Clmul.Shim.Start
