module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Stops
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopBStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.CopyLoops
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.OkRet
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): `start_of(run).cursors`, from 1150

`av_step`, `av_walk`: sixteen cursors at a time (1175); `copy_walk`: from `malloc`'s return (1150), by the loop that the
count chooses, to 1251.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Trace (add_apply add_ofNat_apply)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (eq64)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (rest rest16_spec rest4_spec rest16_eval rest4_eval cond_le4 cond_nz
  cond_ge sub_ofNat_toNat)

public section

/-! ## The ghosts -/

section
variable [Host] {E : Env} {b sp : BitVec 64} {N i : Nat}

omit [Host] in
/-- The end of a loop of `k` at a time. -/
theorem end_eval {x y : BitVec 64} {n r : Nat} (hx : x = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hr : r ≤ n)
    (hy : y = BitVec.ofNat 64 r) : BinOp.apply .sub .W64 x y = BitVec.ofNat 64 (n - r) := by
  have h1 : x.toNat = n := by rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  apply BitVec.eq_of_toNat_eq
  rw [hy, sub_ofNat_toNat (h1.symm ▸ hr), h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Four at a time, over ghost 224. -/
theorem end4 (h : E.vars 224 = BitVec.ofNat 64 N) (hN : N < 2 ^ 64) (h0 : 0 < N) :
    (Sym.bin .sub .W64 (.var 224) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 224)) (.lit 3)) (.lit 0))
      (.lit 4) (.bin .and .W32 (.un .trunc .W32 (.var 224)) (.lit 3)))).eval E = BitVec.ofNat 64 (N - rest 4 N) := by
  have e : (E.vars 224).toNat = N := by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  refine end_eval h hN (rest4_spec h0).2.2.1 ?_
  rw [← e]
  exact rest4_eval { E with vars := fun _ ↦ E.vars 224 }

/-- The rest after sixteen at a time, over ghost 224. -/
theorem rest16_224 (h : E.vars 224 = BitVec.ofNat 64 N) (hN : N < 2 ^ 64) :
    (Sym.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 224)) (.lit 15)) (.lit 0))
      (.lit 16) (.bin .and .W32 (.un .trunc .W32 (.var 224)) (.lit 15))).eval E = BitVec.ofNat 64 (rest 16 N) := by
  have e : (E.vars 224).toNat = N := by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  rw [← e]
  exact rest16_eval { E with vars := fun _ ↦ E.vars 224 }

/-- Sixteen more. -/
theorem av_g0 (G : AvG b sp i E.vars) : AvG b sp (i + 16) (gOf σAv0 E) := by
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.vars 231) = BitVec.ofNat 64 (i + 16) := by
    rw [G.idx, add_ofNat_apply, Nat.add_comm]
  have e2 : BinOp.apply .add .W64 (BitVec.ofNat 64 640) (E.vars 230) =
      sp + BitVec.ofNat 64 (40 * (i + 16) + 32 + 600) := by
    rw [G.src, off_add]
    exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)
  refine ⟨G.blk, e1, e2, ?_, ?_⟩
  · show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 640) (E.vars 230)) (BitVec.ofNat 64 600) = _
    rw [e2, off_sub]
  · show BinOp.apply .add .W64 (E.vars 227) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
      (E.vars 231)) (BitVec.ofNat 64 8)) = _
    rw [e1, off_word, G.blk]

/-- From 1175's end to 1244. -/
theorem av_g1 (he : E.vars 228 = BitVec.ofNat 64 i) (hb : E.vars 227 = b) (hsp : E.vars 223 = sp) :
    AoG b sp i (gOf σAv1 E) := by
  have e2 : BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (E.vars 223) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (E.vars 228) (BinOp.apply .mul .W64 (E.vars 228) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8))) = sp + BitVec.ofNat 64 (40 * i + 32) := by
    rw [he, off_stream, hsp]
  refine ⟨hb, he, e2, e2, ?_⟩
  show BinOp.apply .add .W64 (E.vars 227) (BinOp.apply .mul .W64 (E.vars 228) (BitVec.ofNat 64 8)) = _
  rw [he, off_word, hb]

/-- From 1175's end to 1226. -/
theorem av_g2 (he : E.vars 228 = BitVec.ofNat 64 i) (hb : E.vars 227 = b) (hsp : E.vars 223 = sp) :
    AqG b sp i (gOf σAv2 E) := by
  have e2 : BinOp.apply .add .W64 (BitVec.ofNat 64 152) (BinOp.apply .add .W64 (E.vars 223) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (E.vars 228) (BinOp.apply .mul .W64 (E.vars 228) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8))) = sp + BitVec.ofNat 64 (40 * i + 32 + 120) := by
    rw [he, off_stream, hsp]
  refine ⟨hb, he, e2, (congrArg (BinOp.apply .sub .W64 · (BitVec.ofNat 64 120)) e2).trans (off_sub _ _ _), ?_⟩
  show BinOp.apply .add .W64 (E.vars 227) (BinOp.apply .mul .W64 (E.vars 228) (BitVec.ofNat 64 8)) = _
  rw [he, off_word, hb]

/-- From 1150 to 1175. -/
theorem am_g1 (hb : E.vars 227 = b) (hsp : E.vars 223 = sp) : AvG b sp 0 (gOf σAm1 E) := by
  have e2 : BinOp.apply .add .W64 (E.vars 223) (BitVec.ofNat 64 632) = sp + BitVec.ofNat 64 (40 * 0 + 32 + 600) := by
    rw [hsp, add_apply]
  refine ⟨hb, rfl, e2, (congrArg (BinOp.apply .sub .W64 · (BitVec.ofNat 64 600)) e2).trans (off_sub _ _ _), ?_⟩
  exact (off_word (E.vars 227) 0).trans (by rw [hb])

/-- From 1150 to 1226. -/
theorem am_g2 (hb : E.vars 227 = b) (hsp : E.vars 223 = sp) : AqG b sp 0 (gOf σAm2 E) := by
  have e2 : BinOp.apply .add .W64 (BitVec.ofNat 64 152) (E.vars 223) = sp + BitVec.ofNat 64 (40 * 0 + 32 + 120) := by
    rw [hsp, add_apply, BitVec.add_comm]
  refine ⟨hb, rfl, e2, (congrArg (BinOp.apply .sub .W64 · (BitVec.ofNat 64 120)) e2).trans (off_sub _ _ _), ?_⟩
  exact (off_word (E.vars 227) 0).trans (by rw [hb])

/-- From 1150 to 1244. -/
theorem am_g3 (hb : E.vars 227 = b) (hsp : E.vars 223 = sp) : AoG b sp 0 (gOf σAm3 E) := by
  have e2 : BinOp.apply .add .W64 (BitVec.ofNat 64 32) (E.vars 223) = sp + BitVec.ofNat 64 (40 * 0 + 32) := by
    rw [hsp, add_apply, BitVec.add_comm]
  exact ⟨hb, rfl, e2, e2, (off_word (E.vars 227) 0).trans (by rw [hb])⟩

/-- 1175's test. -/
theorem av_cond {c : Bool} {e : Nat} (h228 : E.vars 228 = BitVec.ofNat 64 e) (h231 : E.vars 231 = BitVec.ofNat 64 i)
    (h64 : e < 2 ^ 64) (hi : i + 16 ≤ e)
    (h : (SBool.not (.cmp .eq .W64 (.var 228) (.bin .add .W64 (.lit 16) (.var 231)))).eval E = c) :
    i + 16 = e ↔ c = false := by
  have e' : (SBool.not (.cmp .eq .W64 (.var 228) (.bin .add .W64 (.lit 16) (.var 231)))).eval E =
      !decide (e = 16 + i) := by
    show (!CmpOp.apply .eq .W64 (E.vars 228) (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.vars 231))) = _
    rw [h228, h231, add_ofNat_apply, eq64 h64 (by omega)]
  rw [← h, e', Bool.not_eq_false', decide_eq_true_eq, Nat.add_comm 16, eq_comm]

end

variable [Host] {X : Px a2Fx} {xb : List Region} {g : Nat → BitVec 64} {st : MachineState} {b sp w : BitVec 64}
  {N i : Nat} {v : Nat → Nat} {R : MachineState → Prop}

/-! ## Sixteen at a time (1175) -/

/-- **Sixteen cursors** (1175): the next sixteen, the last ones (1244), or fours (1226). -/
theorem av_step (hX : X.Ok) (C : Cp X b sp N v xb) (hs : Str X sp N) (hi : i + 16 ≤ N - rest 16 N)
    (hr : 1 ≤ rest 16 N ∧ rest 16 N ≤ 16 ∧ rest 16 N ≤ N) (hnx : i + 16 ≠ N - rest 16 N → i + 32 ≤ N)
    (hA : X.At av xb (CpQ b v i (AvP b sp w N i)) g st)
    (kN : i + 16 ≠ N - rest 16 N → ∀ g' st', X.At av xb (CpQ b v (i + 16) (AvP b sp w N (i + 16))) g' st' →
      Eventually (step1 Host.exe) R st')
    (kL : i + 16 = N - rest 16 N → ∀ g' st', X.At ao xb (CpQ b v (i + 16) (AoP b sp w (i + 16))) g' st' →
      Eventually (step1 Host.exe) R st')
    (kQ : i + 16 = N - rest 16 N → 4 < rest 16 N → ∀ g' st',
      X.At aq xb (CpQ b v (i + 16) (AqP b sp w N (i + 16))) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h64 := C.n64 hX
  have h64' : N - rest 16 N < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) h64
  obtain ⟨hgs, -, -, -, hw, ⟨h228, h229⟩, G⟩ := hA.p
  have hsp : g 223 = sp := (hgs 223 rfl).trans hs.ptr
  have hN : g 224 = BitVec.ofNat 64 N := (hgs 224 rfl).trans hs.cnt
  have e229 : (g 229).toNat = rest 16 N := by rw [h229, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcopy := fun {T : SState} {st' : MachineState} (hT : T ∈ [wAv.S0, wAv.S1, wAv.S2])
    (hw : writesWithin T [(14, 0, 8 * 16)] = true) (hm : Match (av.envAt X.c.k g st.data) T st'.data) ↦
    C.copy (m := 16) hX av_w2 hA G (by omega) (Nat.le_refl _) hm hw (av_store _ hT)
  refine At2.walkB hX.placed hA wAv ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne := mt (av_cond (E := av.envAt X.c.k g st.data) h228 G.idx h64' hi hc.1).1 (by decide)
    have h8 := hnx hne
    obtain ⟨hF, hl⟩ := hcopy List.mem_cons_self (edgeOk2_writes ok_Av.1) hm
    have G' := av_g0 (E := av.envAt X.c.k g st.data) G
    exact kN hne _ st' (C.next hX hA av_w2.rs av_w2 hm hpc free_copy.2.1.1 ok_Av.1 ok_Av.2.1 hl G' hF
      ⟨hw, ⟨h228, h229⟩, G'⟩ (by decide) (by decide) (by omega) (by omega))
  · have he := (av_cond (E := av.envAt X.c.k g st.data) h228 G.idx h64' hi hc.2.1).2 rfl
    obtain ⟨hF, hl⟩ := hcopy (List.mem_cons_of_mem _ List.mem_cons_self) (edgeOk2_writes ok_Av.2.2.1) hm
    have G' := av_g1 (E := av.envAt X.c.k g st.data) (i := i + 16) (he ▸ h228) G.blk hsp
    exact kL he _ st' (C.next hX hA av_w2.rs ao_w2 hm hpc free_copy.2.1.2.1 ok_Av.2.2.1 ok_Av.2.2.2.1 hl G' hF ⟨hw, G'⟩
      (by decide) (by decide) (by omega) (by omega))
  · have he := (av_cond (E := av.envAt X.c.k g st.data) h228 G.idx h64' hi hc.2.1).2 rfl
    have h4 : 4 < rest 16 N := by
      have h := cond_le4 (E := av.envAt X.c.k g st.data) (x := .var 229) (show (g 229).toNat < _ by omega) hc.1
      have h' : ¬ (g 229).toNat ≤ 4 := fun hle ↦ absurd (h.1 hle) (by decide)
      omega
    obtain ⟨hF, hl⟩ := hcopy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (edgeOk2_writes ok_Av.2.2.2.2.1) hm
    have G' := av_g2 (E := av.envAt X.c.k g st.data) (i := i + 16) (he ▸ h228) G.blk hsp
    exact kQ he h4 _ st' (C.next hX hA av_w2.rs aq_w2 hm hpc free_copy.2.1.2.2 ok_Av.2.2.2.2.1 ok_Av.2.2.2.2.2 hl G' hF
      ⟨hw, end4 (E := av.envAt X.c.k g st.data) hN h64 C.pos, G'⟩ (by decide) (by decide) (by omega) (by omega))

/-- **The cursors from 1175 to 1251.** -/
theorem av_walk (hX : X.Ok) (C : Cp X b sp N v xb) (hs : Str X sp N)
    (kB : ∀ g' st', X.At bj xb (CpQ b v N (BjP b w)) g' st' → Eventually (step1 Host.exe) R st') :
    ∀ (u i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + 16 * (u + 1) = N - rest 16 N →
      X.At av xb (CpQ b v i (AvP b sp w N i)) g st → Eventually (step1 Host.exe) R st := by
  have hr := rest16_spec C.pos
  have hr4 := rest4_spec C.pos
  have hr' : 1 ≤ rest 16 N ∧ rest 16 N ≤ 16 ∧ rest 16 N ≤ N := ⟨hr.1, hr.2.1, hr.2.2.1⟩
  have last : ∀ i, i + 16 = N - rest 16 N → ∀ g' st', X.At ao xb (CpQ b v (i + 16) (AoP b sp w (i + 16))) g' st' →
      Eventually (step1 Host.exe) R st' := fun i hi g' st' hA ↦
    ao_walk hX C hs kB (N - (i + 16) - 1) (i + 16) g' st' (by omega) hA
  have four : ∀ i, i + 16 = N - rest 16 N → 4 < rest 16 N → ∀ g' st',
      X.At aq xb (CpQ b v (i + 16) (AqP b sp w N (i + 16))) g' st' → Eventually (step1 Host.exe) R st' :=
    fun i hi h4 g' st' hA ↦ aq_walk hX C hs kB ((N - rest 4 N - (i + 16)) / 4 - 1) (i + 16) g' st' (by omega) hA
  intro u
  induction u with
  | zero =>
    exact fun i g st hi hA ↦ av_step hX C hs (by omega) hr' (by omega) hA (fun h ↦ absurd (by omega) h) (last i) (four i)
  | succ u ih =>
    exact fun i g st hi hA ↦ av_step hX C hs (by omega) hr' (by omega) hA
      (fun _ g' st' ↦ ih (i + 16) g' st' (by omega)) (last i) (four i)

/-! ## The choice (1150) -/

omit [Host] in
/-- The error's layout alignment. -/
theorem am_rdi : wAm.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

/-- **`start_of(run).cursors`** from `malloc`'s return (1150) to 1251; the run stops without a block. -/
theorem copy_walk (hX : X.Ok) (hR : ∀ st', AllocAbort st' → R st') (hcause : g 227 = 0#64 → Host.refuses) (hs : Str X sp N)
    (C : g 227 ≠ 0#64 → Cp X (g 227) sp N v xb) (hA : X.At am xb (fun g _ ↦ g 317 = w) g st)
    (kB : g 227 ≠ 0#64 → ∀ g' st', X.At bj xb (CpQ (g 227) v N (BjP (g 227) w)) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hA' := At2.withRet hA free_Am 4923
  obtain ⟨hgs, -, -, hw⟩ := hA.p
  have hsp : g 223 = sp := (hgs 223 rfl).trans hs.ptr
  have hN : g 224 = BitVec.ofNat 64 N := (hgs 224 rfl).trans hs.cnt
  have hnz : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 227) (.var 227)) (.lit 0)).eval
      ((am.withRet 4923).envAt X.c.k g st.data) = c → c = false → g 227 ≠ 0#64 := fun hc hb h0 ↦
    absurd ((cond_nz hc).1 h0) (by rw [hb]; decide)
  refine At2.walkRetB hX.placed hA free_Am wAm 4923 ⟨fun _ ↦ rfl, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (hR _ (.of_raw hpc.1 (by
      rw [show reg st'.data .rdi = _ from hm.regs .rdi _ am_rdi]; exact (by decide : BitVec.ofNat 64 8 ≠ 0))
        (hcause ((cond_nz hc.1).2 rfl)))), fun
          st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hz := hnz hc.2.2.1 rfl
    have C := C hz
    have kB := kB hz
    have h64 := C.n64 hX
    have hr := rest16_spec C.pos
    have h17 : 17 ≤ N := by
      have h := (cond_ge (E := (am.withRet 4923).envAt X.c.k g st.data) (x := .var 224) (by decide) hc.1).2 rfl
      have h' : 17 ≤ (g 224).toNat := h
      rwa [hN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64] at h'
    have e229 := rest16_224 (E := (am.withRet 4923).envAt X.c.k g st.data) hN h64
    have G' := am_g1 (E := (am.withRet 4923).envAt X.c.k g st.data) rfl hsp
    exact av_walk hX C hs kB ((N - rest 16 N) / 16 - 1) 0 _ st' (by omega) (C.next hX hA' (ws0 := []) rfl av_w2 hm hpc
      free_copy.1.1 ok_Am_4923.1 ok_Am_4923.2.1 (fun q hq ↦ absurd hq List.not_mem_nil) G' Fill.zero
      ⟨hw, ⟨end_eval hN h64 hr.2.2.1 e229, e229⟩, G'⟩ (by decide) (by decide) (by omega) (by omega))
  · have hz := hnz hc.2.2.1 rfl
    have C := C hz
    have kB := kB hz
    have h64 := C.n64 hX
    have hr := rest4_spec C.pos
    have h5 : 5 ≤ N := by
      have h := (cond_ge (E := (am.withRet 4923).envAt X.c.k g st.data) (x := .var 224) (by decide) hc.2.1).2 rfl
      have h' : 5 ≤ (g 224).toNat := h
      rwa [hN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64] at h'
    have G' := am_g2 (E := (am.withRet 4923).envAt X.c.k g st.data) rfl hsp
    exact aq_walk hX C hs kB ((N - rest 4 N) / 4 - 1) 0 _ st' (by omega) (C.next hX hA' (ws0 := []) rfl aq_w2 hm hpc
      free_copy.1.2.1 ok_Am_4923.2.2.1 ok_Am_4923.2.2.2.1 (fun q hq ↦ absurd hq List.not_mem_nil) G' Fill.zero
      ⟨hw, end4 (E := (am.withRet 4923).envAt X.c.k g st.data) hN h64 C.pos, G'⟩ (by decide) (by decide) (by omega)
      (by omega))
  · have hz := hnz hc.2.1 rfl
    have C := C hz
    have kB := kB hz
    have h0 := C.pos
    have G' := am_g3 (E := (am.withRet 4923).envAt X.c.k g st.data) rfl hsp
    exact ao_walk hX C hs kB (N - 1) 0 _ st' (by omega) (C.next hX hA' (ws0 := []) rfl ao_w2 hm hpc free_copy.1.2.2
      ok_Am_4923.2.2.2.2.1 ok_Am_4923.2.2.2.2.2 (fun q hq ↦ absurd hq List.not_mem_nil) G' Fill.zero ⟨hw, G'⟩
      (by decide) (by decide) (by omega) (by omega))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
