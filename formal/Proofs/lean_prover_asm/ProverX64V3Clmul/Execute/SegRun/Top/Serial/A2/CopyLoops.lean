module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Copy
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Stores
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): `start_of(run).cursors`, four and one at a time

`a2Fx`: the ghosts that no step of a2 changes. `ao_walk`, `aq_walk`: the loops of one (1244) and of four (1226) to 1251.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Trace (add_ofNat_apply)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (eq64)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (rest rest4_spec)

@[expose] public section

/-- **The ghosts that no step of a2 changes**: the start's. -/
def a2Fx (j : Nat) : Bool := decide (j < 227 ∨ j = 318)

/-- **The start has the streams**: `N` at `sp`. -/
structure Str [Host] (X : Px a2Fx) (sp : BitVec 64) (N : Nat) : Prop where
  ptr : X.g0 223 = sp
  cnt : X.g0 224 = BitVec.ofNat 64 N

/-- The facts at 1175, 1226 and 1244: `start_of`'s frame and `next_free` (317), and the ghosts. -/
abbrev AvP (b sp w : BitVec 64) (N i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 317 = w ∧ (g 228 = BitVec.ofNat 64 (N - rest 16 N) ∧ g 229 = BitVec.ofNat 64 (rest 16 N)) ∧
    Lp 232 233 600 230 231 227 b sp i g
abbrev AqP (b sp w : BitVec 64) (N i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 317 = w ∧ g 234 = BitVec.ofNat 64 (N - rest 4 N) ∧ Lp 237 238 120 236 235 227 b sp i g
abbrev AoP (b sp w : BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 317 = w ∧ Lp 241 242 0 240 239 227 b sp i g

/-- The facts at 1251: the block, and `start_of`'s frame and `next_free`. -/
abbrev BjP (b w : BitVec 64) (g : Nat → BitVec 64) : Prop := g 227 = b ∧ g 317 = w

/-- The ghosts of 1175, 1226 and 1244, `i` cursors copied. -/
abbrev AvG := Lp 232 233 600 230 231 227
abbrev AqG := Lp 237 238 120 236 235 227
abbrev AoG := Lp 241 242 0 240 239 227

end

public section

variable [Host] {X : Px a2Fx} {xb : List Region} {g : Nat → BitVec 64} {st : MachineState} {b sp w : BitVec 64}
  {N i : Nat} {v : Nat → Nat} {R : MachineState → Prop}

omit [Host] in
theorem av_w2 : W2 av 232 608 233 128 600 230 231 227 := ⟨rfl, rfl, by decide, rfl, rfl⟩

omit [Host] in
theorem aq_w2 : W2 aq 237 128 238 32 120 236 235 227 := ⟨rfl, rfl, by decide, rfl, rfl⟩

omit [Host] in
theorem ao_w2 : W2 ao 241 8 242 8 0 240 239 227 := ⟨rfl, rfl, by decide, rfl, rfl⟩

omit [Host] in
/-- The loops' ghosts are the cuts' own. -/
theorem free_copy : (σFree a2Fx σAm1 = true ∧ σFree a2Fx σAm2 = true ∧ σFree a2Fx σAm3 = true) ∧
    (σFree a2Fx σAv0 = true ∧ σFree a2Fx σAv1 = true ∧ σFree a2Fx σAv2 = true) ∧
    (σFree a2Fx σAq0 = true ∧ σFree a2Fx σAq1 = true) ∧ σFree a2Fx σAo0 = true := by
  decide +kernel

omit [Host] in
/-- The predicted cursors' alignments. -/
theorem a2Aligned_fr : ∀ q ∈ a2Aligned, FrAlign q := fun q hq ↦ by
  simp only [a2Aligned, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  exacts [⟨184, rfl, by decide, rfl⟩, ⟨232, rfl, by decide, rfl⟩]

/-! ## The ghosts after a turn -/

omit [Host] in
/-- One more cursor. -/
theorem ao_g0 [Host] {E : Env} (G : AoG b sp i E.vars) : AoG b sp (i + 1) (gOf σAo0 E) := by
  have e1 : BinOp.apply .add .W64 (E.vars 239) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
    rw [G.idx, add_ofNat_apply]
  have e2 : BinOp.apply .add .W64 (BitVec.ofNat 64 40) (E.vars 240) = sp + BitVec.ofNat 64 (40 * (i + 1) + 32) := by
    rw [G.src, off_add]
    exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)
  refine ⟨G.blk, e1, e2, e2, ?_⟩
  show BinOp.apply .add .W64 (E.vars 227) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 239) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 8)) = _
  rw [e1, off_word, G.blk]

omit [Host] in
/-- Four more. -/
theorem aq_g0 [Host] {E : Env} (G : AqG b sp i E.vars) : AqG b sp (i + 4) (gOf σAq0 E) := by
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 4) (E.vars 235) = BitVec.ofNat 64 (i + 4) := by
    rw [G.idx, add_ofNat_apply, Nat.add_comm]
  have e2 : BinOp.apply .add .W64 (BitVec.ofNat 64 160) (E.vars 236) =
      sp + BitVec.ofNat 64 (40 * (i + 4) + 32 + 120) := by
    rw [G.src, off_add]
    exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)
  refine ⟨G.blk, e1, e2, ?_, ?_⟩
  · show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 160) (E.vars 236)) (BitVec.ofNat 64 120) = _
    rw [e2, off_sub]
  · show BinOp.apply .add .W64 (E.vars 227) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4)
      (E.vars 235)) (BitVec.ofNat 64 8)) = _
    rw [e1, off_word, G.blk]

omit [Host] in
/-- From 1226's end to 1244. -/
theorem aq_g1 [Host] {E : Env} (he : E.vars 234 = BitVec.ofNat 64 i) (hb : E.vars 227 = b) (hsp : E.vars 223 = sp) :
    AoG b sp i (gOf σAq1 E) := by
  have e2 : BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (E.vars 223) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (E.vars 234) (BinOp.apply .mul .W64 (E.vars 234) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8))) = sp + BitVec.ofNat 64 (40 * i + 32) := by
    rw [he, off_stream, hsp]
  refine ⟨hb, he, e2, e2, ?_⟩
  show BinOp.apply .add .W64 (E.vars 227) (BinOp.apply .mul .W64 (E.vars 234) (BitVec.ofNat 64 8)) = _
  rw [he, off_word, hb]

/-! ## One at a time (1244) -/

omit [Host] in
/-- 1244's test. -/
theorem ao_cond [Host] {E : Env} {c : Bool} (hN : E.vars 224 = BitVec.ofNat 64 N) (h239 : E.vars 239 =
    BitVec.ofNat 64 i)
    (h64 : N < 2 ^ 64) (hi : i < N)
    (h : (SBool.not (.cmp .eq .W64 (.var 224) (.bin .add .W64 (.var 239) (.lit 1)))).eval E = c) :
    i + 1 = N ↔ c = false := by
  have e : (SBool.not (.cmp .eq .W64 (.var 224) (.bin .add .W64 (.var 239) (.lit 1)))).eval E = !decide (N = i + 1) := by
    show (!CmpOp.apply .eq .W64 (E.vars 224) (BinOp.apply .add .W64 (E.vars 239) (BitVec.ofNat 64 1))) = _
    rw [hN, h239, add_ofNat_apply, eq64 h64 (by omega)]
  rw [← h, e, Bool.not_eq_false', decide_eq_true_eq, eq_comm]

/-- **A cursor** (1244): the next one, or 1251 after the last. -/
theorem ao_step (hX : X.Ok) (C : Cp X b sp N v xb) (hs : Str X sp N) (hi : i < N) (hA : X.At ao xb (CpQ b v i (AoP b
    sp w i)) g st)
    (kN : i + 1 < N → ∀ g' st', X.At ao xb (CpQ b v (i + 1) (AoP b sp w (i + 1))) g' st' →
      Eventually (step1 Host.exe) R st')
    (kB : i + 1 = N → ∀ g' st', X.At bj xb (CpQ b v N (BjP b w)) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, -, -, hw, G⟩ := hA.p
  have hN : g 224 = BitVec.ofNat 64 N := (hgs 224 rfl).trans hs.cnt
  have hcopy := fun {st' : MachineState} (hm : Match (ao.envAt X.c.k g st.data) wAo.S0 st'.data) ↦
    C.copy (m := 1) hX ao_w2 hA G hi (Nat.le_refl _) hm (edgeOk2_writes ok_Ao.1) ao_store
  refine At2.walkB hX.placed hA wAo ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne := mt (ao_cond (E := ao.envAt X.c.k g st.data) hN G.idx (C.n64 hX) hi hc.1).1 (by decide)
    obtain ⟨hF, hl⟩ := hcopy hm
    exact kN (by omega) _ st' (C.next hX hA ao_w2.rs ao_w2 hm hpc free_copy.2.2.2 ok_Ao.1 ok_Ao.2.1 hl
      (ao_g0 (E := ao.envAt X.c.k g st.data) G) hF ⟨hw, ao_g0 (E := ao.envAt X.c.k g st.data) G⟩
      (by decide) (by decide) (by omega) (by omega))
  · have he := (ao_cond (E := ao.envAt X.c.k g st.data) hN G.idx (C.n64 hX) hi hc.1).2 rfl
    obtain ⟨hF, hl⟩ := hcopy hm
    exact kB he _ st' (Px.next0 (B := bj) hX hA ao_w2.rs rfl rfl rfl (bd := a2Aligned) rfl a2Aligned_fr hm hpc rfl
      ok_Ao.2.2.1 ok_Ao.2.2.2 (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ .inr (hl q hq))
      fun _ _ _ _ ↦ ⟨he ▸ hF, G.blk, hw⟩)

/-- **The cursors one at a time** (1244 to 1251). -/
theorem ao_walk (hX : X.Ok) (C : Cp X b sp N v xb) (hs : Str X sp N)
    (kB : ∀ g' st', X.At bj xb (CpQ b v N (BjP b w)) g' st' → Eventually (step1 Host.exe) R st') :
    ∀ (u i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + (u + 1) = N →
      X.At ao xb (CpQ b v i (AoP b sp w i)) g st → Eventually (step1 Host.exe) R st := by
  intro u
  induction u with
  | zero => exact fun i g st hi hA ↦ ao_step hX C hs (by omega) hA (fun h ↦ absurd h (by omega)) fun _ ↦ kB
  | succ u ih =>
    exact fun i g st hi hA ↦ ao_step hX C hs (by omega) hA (fun _ g' st' ↦ ih (i + 1) g' st' (by omega)) fun _ ↦ kB

/-! ## Four at a time (1226) -/

omit [Host] in
/-- 1226's test. -/
theorem aq_cond [Host] {E : Env} {c : Bool} {e : Nat} (h234 : E.vars 234 = BitVec.ofNat 64 e)
    (h235 : E.vars 235 = BitVec.ofNat 64 i) (h64 : e < 2 ^ 64) (hi : i + 4 ≤ e)
    (h : (SBool.not (.cmp .eq .W64 (.var 234) (.bin .add .W64 (.lit 4) (.var 235)))).eval E = c) :
    i + 4 = e ↔ c = false := by
  have e' : (SBool.not (.cmp .eq .W64 (.var 234) (.bin .add .W64 (.lit 4) (.var 235)))).eval E =
      !decide (e = 4 + i) := by
    show (!CmpOp.apply .eq .W64 (E.vars 234) (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (E.vars 235))) = _
    rw [h234, h235, add_ofNat_apply, eq64 h64 (by omega)]
  rw [← h, e', Bool.not_eq_false', decide_eq_true_eq, Nat.add_comm 4, eq_comm]

/-- **Four cursors** (1226): the next four, or the last ones (1244). -/
theorem aq_step (hX : X.Ok) (C : Cp X b sp N v xb) (hs : Str X sp N) (hi : i + 4 ≤ N - rest 4 N) (hr : 1 ≤ rest 4 N ∧
    rest 4 N ≤ N)
    (hnx : i + 4 ≠ N - rest 4 N → i + 8 ≤ N) (hA : X.At aq xb (CpQ b v i (AqP b sp w N i)) g st)
    (kN : i + 4 ≠ N - rest 4 N → ∀ g' st', X.At aq xb (CpQ b v (i + 4) (AqP b sp w N (i + 4))) g' st' →
      Eventually (step1 Host.exe) R st')
    (kL : i + 4 = N - rest 4 N → ∀ g' st', X.At ao xb (CpQ b v (i + 4) (AoP b sp w (i + 4))) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h64 : N - rest 4 N < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (C.n64 hX)
  obtain ⟨hgs, -, -, -, hw, h234, G⟩ := hA.p
  have hsp : g 223 = sp := (hgs 223 rfl).trans hs.ptr
  have hcopy := fun {T : SState} {st' : MachineState} (hT : T ∈ [wAq.S0, wAq.S1])
    (hw : writesWithin T [(14, 0, 8 * 4)] = true) (hm : Match (aq.envAt X.c.k g st.data) T st'.data) ↦
    C.copy (m := 4) hX aq_w2 hA G (by omega) (Nat.le_refl _) hm hw (aq_store _ hT)
  refine At2.walkB hX.placed hA wAq ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne := mt (aq_cond (E := aq.envAt X.c.k g st.data) h234 G.idx h64 hi hc.1).1 (by decide)
    have h8 := hnx hne
    obtain ⟨hF, hl⟩ := hcopy List.mem_cons_self (edgeOk2_writes ok_Aq.1) hm
    have G' := aq_g0 (E := aq.envAt X.c.k g st.data) G
    exact kN hne _ st' (C.next hX hA aq_w2.rs aq_w2 hm hpc free_copy.2.2.1.1 ok_Aq.1 ok_Aq.2.1 hl G' hF
      ⟨hw, h234, G'⟩ (by decide) (by decide) (by omega) (by omega))
  · have he := (aq_cond (E := aq.envAt X.c.k g st.data) h234 G.idx h64 hi hc.1).2 rfl
    obtain ⟨hF, hl⟩ := hcopy (List.mem_cons_of_mem _ List.mem_cons_self) (edgeOk2_writes ok_Aq.2.2.1) hm
    have G' := aq_g1 (E := aq.envAt X.c.k g st.data) (i := i + 4) (he ▸ h234) G.blk hsp
    exact kL he _ st' (C.next hX hA aq_w2.rs ao_w2 hm hpc free_copy.2.2.1.2 ok_Aq.2.2.1 ok_Aq.2.2.2 hl G' hF ⟨hw, G'⟩
      (by decide) (by decide) (by omega) (by omega))

/-- **The cursors from 1226 to 1251.** -/
theorem aq_walk (hX : X.Ok) (C : Cp X b sp N v xb) (hs : Str X sp N)
    (kB : ∀ g' st', X.At bj xb (CpQ b v N (BjP b w)) g' st' → Eventually (step1 Host.exe) R st') :
    ∀ (u i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + 4 * (u + 1) = N - rest 4 N →
      X.At aq xb (CpQ b v i (AqP b sp w N i)) g st → Eventually (step1 Host.exe) R st := by
  have hr := rest4_spec C.pos
  have last : ∀ i, i + 4 = N - rest 4 N → ∀ g' st', X.At ao xb (CpQ b v (i + 4) (AoP b sp w (i + 4))) g' st' →
      Eventually (step1 Host.exe) R st' := fun i hi g' st' hA ↦
    ao_walk hX C hs kB (N - (i + 4) - 1) (i + 4) g' st' (by omega) hA
  intro u
  induction u with
  | zero =>
    exact fun i g st hi hA ↦ aq_step hX C hs (by omega) ⟨hr.1, hr.2.2.1⟩ (by omega) hA (fun h ↦ absurd (by omega) h) (last i)
  | succ u ih =>
    exact fun i g st hi hA ↦ aq_step hX C hs (by omega) ⟨hr.1, hr.2.2.1⟩ (by omega) hA
      (fun _ g' st' ↦ ih (i + 4) g' st' (by omega)) (last i)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
