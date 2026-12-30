module

public import ProverX64V3Clmul.Shim.StartK.FGVwS

/-!
# `start`'s phase G: a stream pushed (`pushW5`)

After the stream's `push_mut` into the witness: the record pointer past the stream, the value
counts' pointer past its counts; another record (`streams`), or none (`tail`, phase H).

- `ofNat_inj_le`: two addresses up to `2 ^ 64`, the larger nonzero, equal as words;
- `ent_end`: the value counts' area's end;
- `pushW5_streams`, `pushW5_tail`, `pushW5_step`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-- Two addresses up to `2 ^ 64`, the smaller nonzero, equal as words: equal. -/
theorem ofNat_inj_le {a b : Nat} (hab : a ≤ b) (hb : b ≤ 2 ^ 64) (ha : 0 < a)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e
  generalize hN : (2 : Nat) ^ 64 = N at hb e
  by_cases hbN : b = N
  · subst hbN
    rw [Nat.mod_self] at e
    by_cases haN : a = b
    · exact haN
    · rw [Nat.mod_eq_of_lt (by omega)] at e; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact e

section
variable [Host] {c : SC}

/-- **The value counts' area's end**, its pointer as `start` keeps it. -/
theorem ent_end (h : SHyp c) : areaPtr c.pE c.A.entries.length 8 + 8 * c.A.entries.length ≤ 2 ^ 64 := by
  unfold areaPtr
  by_cases h0 : c.A.entries.length = 0
  · rw [ite_eq_left h0, h0]; decide
  · rw [ite_eq_right h0]
    exact (ent_word h (i := 0) (by omega)).2.2

/-- The stream records' area's start, not `0`. -/
theorem pS_pos (h : SHyp c) (hne : c.A.streams.length ≠ 0) : 0 < c.pS := by
  have := (area_ok h (j := 5) (by decide)).2 hne
  exact Nat.pos_of_ne_zero this.1

/-- `pushW5`'s leaf: the record pointer past the stream. -/
theorem pushW5_84 {g : Nat → BitVec 64} {k : Nat} (h84 : g 84 = BitVec.ofNat 64 (c.pS + 16 * k)) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 84) = BitVec.ofNat 64 (c.pS + 16 * (k + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [h84, ← BitVec.ofNat_add]
  congr 1
  ring

/-- **Another stream record**: the streams' loop's head at it. -/
theorem pushW5_streams (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c pushW5 (PPushW5 c) g s) {s1 : MachineState}
    (hm : Match (pushW5.envAt c.k g s.data) wPushW5.S0 s1.data)
    (hc : ((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.var 84)) (.var 85)).not).eval
      (pushW5.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + streams.i)) :
    AtS c streams (PStreams c) (gOf σPushW50_streams (pushW5.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hlead, ⟨hk, h84, h85⟩, h87, hle, h39, h38, hkv, h41,
    h40, hG⟩ := hA.p
  have henv : (pushW5.envAt c.k g s.data).vars = g := rfl
  have hne : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 84) ≠ g 85 := condNe hc
  have hend := (srec_word h hk (t := 0) (by decide)).2.2
  have hpS := pS_pos h (by omega)
  have hk1 : k + 1 < c.A.streams.length := by
    rcases Nat.lt_or_ge (k + 1) c.A.streams.length with h' | h'
    · exact h'
    · exfalso; apply hne; rw [pushW5_84 h84, h85, show k + 1 = c.A.streams.length by omega]
  have hk' : ∀ j, j ≠ 84 → j ≠ 38 → gOf σPushW50_streams (pushW5.envAt c.k g s.data) j = g j :=
    fun j a1 a2 ↦ gOf_off henv fun q hq ↦ by
      simp only [σPushW50_streams, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact a1
      · exact a2
  have g84 : gOf σPushW50_streams (pushW5.envAt c.k g s.data) 84 =
      BitVec.ofNat 64 (c.pS + 16 * (k + 1)) := by
    rw [gOf_some rfl]; exact pushW5_84 h84
  have hee := ent_end h
  have g38 : (gOf σPushW50_streams (pushW5.envAt c.k g s.data) 38).toNat =
      (areaPtr c.pE c.A.entries.length 8 + 8 * (ke + (c.A.streams[k]!).2)) % 2 ^ 64 := by
    rw [gOf_some rfl]
    show (BinOp.apply .add .W64 (g 38) (BinOp.apply .mul .W64 (g 87) (BitVec.ofNat 64 8))).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_add, BitVec.toNat_mul, h38, h87, BitVec.toNat_ofNat]
    rw [← Nat.add_mod]
    congr 1
    ring
  have hk1' : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hal6 : ∀ d : MachineData, ∀ q ∈ streams.aliases,
      q.1.eval (streams.envAt c.k (gOf σPushW50_streams (pushW5.envAt c.k g s.data)) d) =
        (streams.envAt c.k (gOf σPushW50_streams (pushW5.envAt c.k g s.data)) d).base q.2.1 +
          BitVec.ofInt 64 q.2.2 := fun d q hq ↦ by
    simp only [streams, mk, List.mem_singleton] at hq
    subst hq
    show gOf σPushW50_streams (pushW5.envAt c.k g s.data) 84 = _ + BitVec.ofInt 64 0
    rw [Env.base_eq (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨hok, hlim, hcv⟩ := ckPushW50_streams
  refine edge_step h rfl hA hG.base hm hpc (B := streams) (P' := PStreams c)
    (σs := σPushW50_streams) (p := 6) hok hlim hcv
    (area_fresh6 h (j := 84) (n := 16) rfl rfl rfl
      (by rw [hk' 17 (by decide) (by decide)]; exact hA.fixed.base_eq)
      (by rw [hk' 5 (by decide) (by decide)]; exact hA.fixed.regs .rdi)
      (by rw [hk' 3 (by decide) (by decide)]; exact hA.fixed.regs .rdx) hk1' (by decide)
      (by
        unfold NoWrap; rw [g84, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      fun t ht ↦ by rw [g84]; exact srec_byte h hk1 ht)
    (hal6 s1.data) (fun q hq ↦ by simp [streams, mk] at hq) fun hb1 hsame ↦ ?_
  have hG1 := (GCore.edge h rfl hA.fixed hlim (by decide) (by decide) hG hsame hb1).1
  have hG' := GCore.congr (g' := gOf σPushW50_streams (pushW5.envAt c.k g s.data))
    (fun j h1 h2 ↦ hk' j (by omega) (by omega)) (fun j h1 h2 ↦ hk' j (by omega) (by omega)) hG1
  refine ⟨o, names, prog, byPc, w, k + 1, ke + (c.A.streams[k]!).2, kv, hlead.2, hlead.1, hk1, g84,
    ?_, ⟨hle, hkv, ?_, g38, ?_, ?_⟩, hG'⟩
  · rw [hk' 85 (by decide) (by decide)]; exact h85
  · rw [hk' 39 (by decide) (by decide)]; exact h39
  · rw [hk' 41 (by decide) (by decide)]; exact h41
  · rw [hk' 40 (by decide) (by decide)]; exact h40

/-- **No stream record left**: phase H's start `tail`. -/
theorem pushW5_tail (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c pushW5 (PPushW5 c) g s) {s1 : MachineState}
    (hm : Match (pushW5.envAt c.k g s.data) wPushW5.S0 s1.data)
    (hc : ((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.var 84)) (.var 85)).not).eval
      (pushW5.envAt c.k g s.data) = false)
    (hpc : s1.pc = Host.addrOf (c.k + tail.i)) :
    AtS c tail (PTail c) (gOf σPushW50_tail (pushW5.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hlead, ⟨hk, h84, h85⟩, h87, hle, h39, h38, hkv, h41,
    h40, hG⟩ := hA.p
  have henv : (pushW5.envAt c.k g s.data).vars = g := rfl
  have heq : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 84) = g 85 := condEq hc
  have hend := (srec_word h hk (t := 0) (by decide)).2.2
  have hpS := pS_pos h (by omega)
  have hk1 : k + 1 = c.A.streams.length := by
    rw [pushW5_84 h84, h85] at heq
    have := ofNat_inj_le (a := c.pS + 16 * (k + 1)) (b := c.pS + 16 * c.A.streams.length)
      (by omega) hend (by omega) heq
    omega
  have hid : gOf σPushW50_tail (pushW5.envAt c.k g s.data) = g := gOf_id (by decide) henv
  obtain ⟨hok, hlim, hcv⟩ := ckPushW50_tail
  refine edge_step h rfl hA hG.base hm hpc (B := tail) (P' := PTail c) (σs := σPushW50_tail)
    (p := 6) hok hlim hcv (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_
  have hG1 := (GCore.edge h rfl hA.fixed hlim (by decide) (by decide) hG hsame hb1).1
  rw [hid]
  have hlead' := hlead.2
  rw [hk1, List.drop_length, streamsAt_nil, pure_bind] at hlead'
  refine ⟨o, prog, byPc, w, c.A.entries.drop (ke + (c.A.streams[k]!).2), c.ct.values.drop kv,
    hlead', by simpa only [List.append_nil] using hG1.base, hG1.names.2.1, hG1.names.2.2.2.1,
    hG1.ops, hG1.map, hG1.wit, ?_, ?_⟩
  · rw [h39, List.length_drop]
  · rw [h41, List.length_drop]
    show c.A.values.length - kv = (c.A.values.map limbWords).length - kv
    rw [List.length_map]

/-- **After the stream's push**: `streams` or `tail`. -/
theorem pushW5_step (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kStreams : ∀ g s, AtS c streams (PStreams c) g s → Eventually (step1 Host.exe) Q s)
    (kTail : ∀ g s, AtS c tail (PTail c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c pushW5 (PPushW5 c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  exact At2.walk hp hA wPushW5 ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ kStreams _ s1 (pushW5_streams h hA hm hc.1 hpc),
      fun s1 ⟨hm, hc, hpc⟩ ↦ kTail _ s1 (pushW5_tail h hA hm hc.1 hpc), trivial⟩

end

end

end ProverX64V3Clmul.Shim.StartK
