module

public import ProverX64V3Clmul.Ntt.Rebuild.Coset
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `Rebuild::run`'s closure: the loops

- `coset_run`, `cosets_run`: a coset, and the loop over the cosets, to the end of the 8 lanes (140).
- `fill_call`: the closure's call of `Stage::fill` (145 to 153). `oct_run`: 8 lanes, from 145 to 140.
- `task_run`: a batch, from 104 to its end (568). `tasks_run`: the loop over the claim's batches, to 575.
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep
open ProverX64V3Clmul.Ntt.RunClosure02 (code)
open ProverAsm.Witness.X64.Tramp (Copied)
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.Fill (StageAt stageOf FillArgs fillStack fillWord fill_in fillWord_stageFill)
open ProverX64V3Clmul.Ntt.GatheredRun (lanesOf layersWide lanes_ofFn layers_lane runLayersTables_pos nttEvals_pos)
open ProverAsm.Commit.X64.RunLayers.Wide (RunLayersLivePre RunLayersLivePost LiveRd)

set_option Elab.async false

@[expose] public section

/-- **At 8 lanes** (145): lanes `8 o` to `8 o + 7` of batch `t`. -/
structure OctAt [Host] (D : Disp) (x : RbArgs) (k ka kf kr kl N0 : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (len : Nat) (d0 : DataMem) (t o : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 145)
  r8 : reg st.data .r8 = BitVec.ofNat 64 o
  loop : Loop D x k ka kf kr kl N0 c m0 γ line len d0 (taskW x t ++ bodyW x m0 (cellOf D c) line.1 t) t o 0 0 st.data

/-- The frame's words from `Stage::fill`'s call on. -/
def filW (x : RbArgs) (m0 : MachineData) (cell p : BitVec 64) (t o : Nat) : List (Nat × BitVec 64) :=
  (80, BitVec.ofNat 64 o) :: (taskW x t ++ bodyW x m0 cell p t)

/-- **At a batch** (104). -/
structure BatAt [Host] (D : Disp) (x : RbArgs) (k ka kf kr kl N0 : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (len : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 104)
  loop : Loop D x k ka kf kr kl N0 c m0 γ line len d0 (bodyW x m0 (cellOf D c) line.1 t) t 0 0 0 st.data

end

public section

section
variable [Host] {D : Disp} {x : RbArgs} {k ka kf kr kl N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {t o i j e ℓ : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}
  {ws : List (Nat × BitVec 64)} {d0 : DataMem} {len : Nat} {pos : Nat}

/-! ## The cosets -/

omit [Host] in
/-- The first sub-blocks of the cosets are in order. -/
theorem start_mono (hS : x.Shape) : ∀ {a b : Nat}, a ≤ b → b ≤ x.cnt → x.start a + (b - a) ≤ x.start b
  | a, b, h, hb => by
    induction b, h using Nat.le_induction with
    | base => omega
    | succ b h ih =>
      have T := hS.coset b hb
      have h1 := ih (by omega)
      have h2 := T.next
      have h3 := T.some
      omega

/-- The records' addresses do not wrap. -/
theorem Cx.recs (C : Cx D x k ka kf kr kl N0 c m0 γ d) : 48 * x.cnt < 2 ^ 64 := by
  have hS := C.at_.shape
  have h1 := start_mono hS (Nat.zero_le x.cnt) (Nat.le_refl _)
  rw [hS.last] at h1
  have h2 : x.out.toNat + 8 * (x.outRows * x.n) ≤ 2 ^ 64 := C.at_.outNw
  have h3 : 8 ≤ 2 ^ x.ls := Nat.pow_le_pow_right (n := 2) (by decide) hS.sub8
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left x.subs.length h3) hS.n_ge
  unfold RbArgs.outRows at h2
  omega

/-- **After a coset**: the next one, or the end of the 8 lanes. -/
theorem coset_next (hpc : st.pc = Host.addrOf (k + 168)) (hi : i < x.cnt)
    (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 (cosL x m0 (cellOf D c) line.1 t o i) t o (x.start (i + 1)) 0
        st.data)
    (hT : Staged x line.1 t o st.data.dmem) :
    Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe) (fun s =>
      (i + 1 < x.cnt ∧ CosAt D x k ka kf kr kl N0 c m0 γ line len d0 t o (i + 1) s) ∨
          (i + 1 = x.cnt ∧ s.pc = Host.addrOf (k + 140) ∧
        Loop D x k ka kf kr kl N0 c m0 γ line len d0 (octL x m0 (cellOf D c) line.1 t o) t o (x.start x.cnt) 0 s.data))
            st := by
  have C := H.cx
  have hrc := C.recs
  obtain ⟨hwf, hm, hRd, hWr⟩ := C.fr_only (ret := 0) H.rsp
  have f1 : (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0).load 0 96 8 = x.recAt i :=
    H.frame.load rfl (by simp [cosL, cosW])
  have f2 : (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0).load 0 144 8 = x.recAt x.cnt :=
    H.frame.load rfl (by simp [cosL, octL, octW])
  have enext : (Sym.bin .add .W64 (.lit 48) (.load 0 96 8)).eval (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0) =
      x.recAt (i + 1) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (Env.load _ 0 96 8) = _
    rw [f1, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, RbArgs.recAt, ProverAsm.Runtime.add_ofNat_add]
    rfl
  have hcond : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 48) (.load 0 96 8)) (.load 0 144 8)).eval
      (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0) = decide (i + 1 = x.cnt) := by
    show (low .W64 ((Sym.bin .add .W64 (.lit 48) (.load 0 96 8)).eval _) == low .W64 (Env.load _ 0 144 8)) = _
    rw [low_W64, low_W64, enext, f2, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp h)
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at h
    omega
  obtain ⟨S0, hw, m1, r1⟩ := wV_ok
  have fin : ∀ s : MachineState, Match (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0) S0 s.data →
      Loop D x k ka kf kr kl N0 c m0 γ line len d0 (octL x m0 (cellOf D c) line.1 t o) t o (x.start (i + 1)) 0 s.data ∧
        reg s.data .rbx = x.recAt (i + 1) ∧ ∀ q, s.data.dmem.get? q = st.data.dmem.get? q := fun s hm' => by
    have hd : ∀ q, s.data.dmem.get? q = st.data.dmem.get? q := same_leaf hm' hwf m1
    exact ⟨H.step (fun q hq => by rw [hd]; exact hq) (fun q _ => hd q)
      ((regs_get hm' r1 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (fr_add m0 0 8)) (hm'.df.trans H.df)
      ((Frame.keep H.frame (fun w hw => cosL_at (j := 0) (cosL_sub hw)) fun u _ _ => hd _).sub fun w hw => octL_sub hw),
      (regs_get hm' r1 (r := .rbx) (v := .bin .add .W64 (.lit 48) (.load 0 96 8)) (by simp)).trans enext, hd⟩
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial⟩ hRd hWr hpc hm ⟨?_, ?_, trivial⟩
  · rintro s ⟨hm', ⟨h1, -⟩, hpc⟩
    have h1 := hcond.symm.trans h1
    rw [decide_eq_true_iff] at h1
    obtain ⟨a1, -, -⟩ := fin s hm'
    exact .done _ (.inr ⟨h1, hpc, h1 ▸ a1⟩)
  · rintro s ⟨hm', ⟨h1, -⟩, hpc⟩
    have h1 := hcond.symm.trans h1
    rw [decide_eq_false_iff_not] at h1
    obtain ⟨a1, a2, a3⟩ := fin s hm'
    exact .done _ (.inl ⟨by omega, hpc, a2, a1, fun r hr l hl u hu => (a3 _).trans (hT r hr l hl u hu)⟩)

/-- **A coset**, from 173 to the next one, or to the end of the 8 lanes. -/
theorem coset_run (R : CosAt D x k ka kf kr kl N0 c m0 γ line len d0 t o i st) (hi : i < x.cnt) (hlo : c.start ≤ t)
    (hhi : t < c.stop)
    (ho : o < x.n / 8) : Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) (fun s => D.stop s ∨
      (i + 1 < x.cnt ∧ CosAt D x k ka kf kr kl N0 c m0 γ line len d0 t o (i + 1) s) ∨
          (i + 1 = x.cnt ∧ s.pc = Host.addrOf (k + 140) ∧
        Loop D x k ka kf kr kl N0 c m0 γ line len d0 (octL x m0 (cellOf D c) line.1 t o) t o (x.start x.cnt) 0 s.data))
            st := by
  refine (layers_call R hi hhi ho).bindR fun s1 h => ?_
  rcases h with h | B
  · exact .done _ (.inl h)
  have hLs := (R.loop.cx.at_.shape.coset i hi).some
  refine (toRun (rows_start R hi B hlo hhi ho)).bindR fun s2 R2 => ?_
  refine (rows_run hlo hhi ho hi ((x.live i).length - 1) 0 s2 (by omega) R2).bindR fun s3 ⟨h1, h2, h3⟩ => ?_
  exact (toRun (coset_next h1 hi h2 h3)).monoR fun s h => .inr h

/-- **The loop over the cosets**, from coset `i`. -/
theorem cosets_run (hlo : c.start ≤ t) (hhi : t < c.stop) (ho : o < x.n / 8) :
    ∀ (n i : Nat) (st : MachineState), i + n + 1 = x.cnt → CosAt D x k ka kf kr kl N0 c m0 γ line len d0 t o i st →
      Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
          (fun s => D.stop s ∨ (s.pc = Host.addrOf (k + 140) ∧
        Loop D x k ka kf kr kl N0 c m0 γ line len d0 (octL x m0 (cellOf D c) line.1 t o) t o (x.start x.cnt) 0 s.data))
            st := by
  intro n
  induction n with
  | zero =>
    intro i st hi R
    refine (coset_run R (by omega) hlo hhi ho).monoR fun s h => h.imp_right fun h => ?_
    rcases h with ⟨h, -⟩ | ⟨-, h1, h2⟩
    · omega
    · exact ⟨h1, h2⟩
  | succ n ih =>
    intro i st hi R
    refine (coset_run R (by omega) hlo hhi ho).bindR fun s h => ?_
    rcases h with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact .done _ (.inl h)
    · exact ih (i + 1) s (by omega) h
    · omega

/-! ## `Stage::fill` -/

omit [Host] in
/-- A record of `Stage::fill` where its bytes agree. -/
theorem stageAt_congr {a : BitVec 64} {s : ProverX64V3Clmul.Ntt.Fill.Stage} {d d' : DataMem} (h : StageAt d a s)
    (hd : ∀ q, InRange a 48 q → d'.get? q = d.get? q) : StageAt d' a s := by
  have g : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 48 → KeccakF.WordAt d (a + BitVec.ofNat 64 o) v →
      KeccakF.WordAt d' (a + BitVec.ofNat 64 o) v := fun {o v} ho hw u hu => by
    have h8 : u < 8 := by simpa using hu
    refine (hd _ ?_).trans (hw u hu)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_ofLt (by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h1' := g (o := 0) (by decide) (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1'
  exact ⟨h1', g (o := 8) (by decide) h2, g (o := 16) (by decide) h3, g (o := 24) (by decide) h4,
    g (o := 32) (by decide) h5, g (o := 40) (by decide) h6, h7⟩

/-- **From 8 lanes to `Stage::fill`, and to its return** (153): the stage is there. -/
theorem fill_call (R : OctAt D x k ka kf kr kl N0 c m0 γ line len d0 t o st) (hhi : t < c.stop) (ho : o < x.n / 8) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) (fun s => s.pc = Host.addrOf (k + 153) ∧
      Loop D x k ka kf kr kl N0 c m0 γ line len d0 (filW x m0 (cellOf D c) line.1 t o) t o 0 0 s.data ∧
          Staged x line.1 t o s.data.dmem) st := by
  have H := R.loop
  have C := H.cx
  have hS := C.at_.shape
  have W := C.at_.words
  have h0 := C.pre.stack
  have hroom : 504 ≤ D.S := C.at_.roomFill
  have hS320 : 320 ≤ D.S := by omega
  obtain ⟨hwf, hm, hRd, hWr⟩ := C.fr_only (ret := (Host.addrOf (k + 153)).toBitVec) H.rsp
  have fl : ∀ {o' : Nat} {v : BitVec 64}, (o', v) ∈ taskW x t ++ bodyW x m0 (cellOf D c) line.1 t →
      (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) (Host.addrOf (k + 153)).toBitVec).load 0 o' 8 = v := fun h =>
    H.frame.load rfl h
  obtain ⟨S0, hw, ok, hr⟩ := wJ_ok
  -- the call
  refine Eventually.bindR (toRun (P := fun s => s.pc = Kraken.label! fillL ∧ retOf s.data = Host.addrOf (k + 153) ∧
    rspOf s.data = fr m0 0 ∧ s.data.df = false ∧ Kept st.data.dmem s.data.dmem ∧
    SameOutside st.data.dmem s.data.dmem (InRange (fr m0 0) 328) ∧
        Frame (filW x m0 (cellOf D c) line.1 t o) m0 s.data.dmem ∧
    reg s.data .rdi = x.self + 24#64 ∧ reg s.data .rsi = line.1 ∧ reg s.data .rdx = BitVec.ofNat 64 (x.rows * 64) ∧
    reg s.data .rcx = BitVec.ofNat 64 (8 * t) ∧ reg s.data .r8 = BitVec.ofNat 64 o)
    (go C.at_.code hw hwf ⟨rfl, trivial⟩ hRd hWr R.pc hm ⟨?_, trivial⟩)) ?_
  · rintro s ⟨hm', -, hpc⟩
    obtain ⟨u3, u1, u2⟩ := leaf_frame (s := 0) hm' hwf (fun u => by rw [fr_add, Nat.zero_add, Nat.zero_add]) rfl ok
      H.frame (nw := [(80, BitVec.ofNat 64 o)])
      (fun n hn => ⟨_, List.mem_cons_self, (by rw [List.mem_singleton.mp hn]; rfl), by
        rw [List.mem_singleton.mp hn]; exact R.r8⟩)
      (fun v hv => .inr ⟨_, List.mem_cons_self, by rw [List.mem_singleton.mp hv]; rfl⟩) rfl
    exact .done _ ⟨hpc.1, hpc.2, (regs_get hm' hr (r := .rsp) (v := .ptr 0 0) (by simp)).trans (ofInt_zero _).symm,
      hm'.df.trans H.df, u1, u2, u3,
      (regs_get hm' hr (r := .rdi) (v := .load 0 128 8) (by simp)).trans (fl (by simp [bodyW, restW])),
      (regs_get hm' hr (r := .rsi) (v := .load 0 88 8) (by simp)).trans (fl (by simp [bodyW, restW])),
      (regs_get hm' hr (r := .rdx) (v := .load 0 48 8) (by simp)).trans (fl (by simp [bodyW, restW])),
      (regs_get hm' hr (r := .rcx) (v := .load 0 136 8) (by simp)).trans (fl (by simp [taskW])),
      (regs_get hm' hr (r := .r8) (v := .reg .r8) (by simp)).trans R.r8⟩
  rintro s1 ⟨hpc, hret, hsp, hdf, hk1, hs1, hF1, hdi, hsi, hdx, hcx, h8⟩
  have hs1' : SameOutside st.data.dmem s1.data.dmem (scratchRet m0 D.S) := hs1.mono fun q hq => C.frame_stk hq
  have C1 := C.move hk1 (hs1'.mono fun q hq => jWr_stk hq)
  -- the numbers
  have hrp := hS.rows_pos
  have hwd := H.words
  have hlnw := H.lnw
  have hwe : x.words = x.rows * 128 := rfl
  have hst := hS.start
  have hdp := hS.deep
  have hdim := hS.dim
  have hd8 := hS.sub_dvd
  have ht8 : t < 2 ^ x.ls / 8 := by
    have := C.co.2.1
    rw [C.at_.tasks] at this
    omega
  have hB : (rebuildGp x.p).B = x.rows * 2 ^ x.ls := hS.rows_eq.symm
  have hls : (rebuildGp x.p).logStep = x.ls := by
    show x.p.logD - x.p.start - (x.p.deepStart - x.p.start) = x.p.logD - x.p.deepStart
    omega
  have hrec : StageAt s1.data.dmem (x.self + 24#64) (stageOf (rebuildGp x.p) x.msgPtr x.msg.size x.nLanes) :=
    stageAt_congr W.stage fun q hq => C1.words q (.inl ⟨(x.self, 72), env_rs (by simp),
      ProverX64V3Clmul.Ntt.GatheredRun.part_in (o := 24) (show 24 + 48 ≤ 72 by decide) hq⟩)
  have hBlt : (rebuildGp x.p).B < 2 ^ 64 := hrec.2.2.2.2.2.2.2.2.2.1
  have hnlt : x.n < 2 ^ 64 := hrec.2.2.2.2.2.2.2.2.2.2
  have hsB : 2 ^ x.ls ≤ (rebuildGp x.p).B := by
    rw [hB]
    exact Nat.le_mul_of_pos_left _ hrp
  have hlen : (reg s1.data .rdx).toNat = x.rows * 64 := by
    rw [hdx]
    exact toNat_ofNat_lt (by omega)
  have hq0 : x.rows * 64 / 64 = x.rows := Nat.mul_div_cancel _ (by decide)
  have hcx' : (reg s1.data .rcx).toNat = 8 * t := by
    rw [hcx]
    exact toNat_ofNat_lt (by omega)
  have h8' : (reg s1.data .r8).toNat = o := by
    rw [h8]
    exact toNat_ofNat_lt (by omega)
  have hmn : x.nLanes * (rebuildGp x.p).B = x.msg.size := hS.size.symm
  have hm0 : 0 < x.msg.size := by
    rw [hS.size]
    exact Nat.mul_pos hS.data (Nat.two_pow_pos _)
  have hl : ∀ q, InRange line.1 (8 * (x.rows * 64)) q → InWords (γ.tok c.worker) q := fun q hq =>
    lines_words H.tok (Nat.lt_of_lt_of_le hq (by unfold lineBytes; omega))
  have hlne : 0 < line.1.toNat := by
    have hb : lineBlock line ∈ γ.tok c.worker := by rw [H.tok]; exact mem_lineTok.2 ⟨rfl, by omega⟩
    have h3 : line.1 ≠ 0 := (C.ghost.1.2.1.2.2 _ (C.ghost.2.1 _ C.co.2.2 _ hb)).2.2.1
    exact Nat.pos_of_ne_zero fun h => h3 (BitVec.eq_of_toNat_eq h)
  have hmr : (x.msgPtr, 8 * x.msg.size) ∈ x.rs := env_rs (by simp)
  have hsr : (x.self, 72) ∈ x.rs := env_rs (by simp)
  have hself : ∀ q, InRange (x.self + 24#64) 48 q → InRange x.self 72 q := fun q hq =>
    ProverX64V3Clmul.Ntt.GatheredRun.part_in (o := 24) (show 24 + 48 ≤ 72 by decide) hq
  -- the callee's stack
  have hrsp0 : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 320 := hsp.trans (fr_zero m0)
  have hcs : ∀ q, scratchRet s1.data fillStack q → scratchRet m0 D.S q := fun q hq =>
    callee_stk h0.1 h0.2.1 hrsp0 (show 184 + 320 ≤ D.S by omega) hq
  have hsk : StackOk s1.data fillStack := by
    have h1 := h0.1
    have h2 := h0.2.1
    have e := fr_toNat h0 hS320 (o := 0) (by decide)
    have e184 : fillStack = 184 := rfl
    exact ⟨by rw [hsp, e]; omega, by rw [hsp, e]; omega, fun j hj => C1.stk_map (hcs _
      (ProverAsm.Runtime.inRange_ofLt hj))⟩
  have hmsg : ∀ w < x.msg.size, KeccakF.WordAt s1.data.dmem (x.msgPtr + BitVec.ofNat 64 (8 * w))
      (ProverX64V3Clmul.Ntt.Fill.msgWord x.msg w) := fun w hw => by
    have hk : KsAt s1.data.dmem x.msgPtr x.msg.toList :=
      ProverX64V3Clmul.Ntt.HandOver.ksAt_of_agree W.msg fun j hj => C1.region_eq hmr j (by
        rwa [Array.length_toList] at hj)
    refine ProverX64V3Clmul.Ntt.GatheredRun.kword (ProverX64V3Clmul.Mle.MleEval.ksAt_word hk (i := w) (by
      rw [Array.length_toList]; exact hw)) ?_
    unfold ProverX64V3Clmul.Ntt.Fill.msgWord
    rw [show x.msg.toList.getD w 0 = x.msg.getD w 0 by
      rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]]
    rfl
  let Q : ProverX64V3Clmul.Ntt.Fill.Run := ⟨stageOf (rebuildGp x.p) x.msgPtr x.msg.size x.nLanes,
    ProverX64V3Clmul.Ntt.Fill.msgWord x.msg, s1.data⟩
  have hP : Q.Pre := by
    refine ⟨hsk, ?_, fun w hw => hmsg w (by rw [← hmn]; exact hw), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show StageAt s1.data.dmem (reg s1.data .rdi) _
      rw [hdi]
      exact hrec
    · show FillArgs _ (reg s1.data .rdx).toNat (reg s1.data .rcx).toNat (reg s1.data .r8).toNat
      rw [hlen, hcx', h8']
      refine ⟨by omega, ?_, hS.lanes, ?_, fun _ => ?_, Nat.le_of_eq hmn⟩
      · show 8 * o + 8 ≤ x.n
        omega
      · show (rebuildGp x.p).logStep < 64
        rw [hls]
        show x.p.logD - x.p.deepStart < 64
        omega
      · show 8 * t + (x.rows * 64 / 64 - 1) * 2 ^ (rebuildGp x.p).logStep + 8 ≤ (rebuildGp x.p).B
        rw [hq0, hB, hls]
        have e : x.rows * 2 ^ x.ls = (x.rows - 1) * 2 ^ x.ls + 2 ^ x.ls := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hrp]
        omega
    · show Mapped s1.data.dmem (reg s1.data .rsi) (8 * (reg s1.data .rdx).toNat)
      rw [hsi, hlen]
      exact fun u hu => (C1.facts (jWr_tok (hl _ (ProverAsm.Runtime.inRange_ofLt hu)))).2.1
    · show 8 * (reg s1.data .rdx).toNat < 2 ^ 63
      rw [hlen]
      omega
    · show NoWrap (reg s1.data .rdi) 48
      rw [hdi]
      have h := (C1.ro_sub hsr (o := 24) (n := 48) (by decide) (show 24 + 48 ≤ 72 by decide)).nw
      exact h
    · show NoWrap x.msgPtr (8 * (x.nLanes * (rebuildGp x.p).B))
      rw [hmn]
      exact C.at_.nw _ hmr
    · show NoWrap (reg s1.data .rsi) (8 * (reg s1.data .rdx).toNat)
      rw [hsi, hlen]
      unfold NoWrap
      omega
    · show Apart (stackBelow s1.data fillStack) (fillStack + 8) (reg s1.data .rdi) 48
      rw [hdi]
      exact apart_of (by decide) (by decide) fun q h1 h2 => (C1.region hsr).2 q (hself q h2) (hcs q h1)
    · show Apart (stackBelow s1.data fillStack) (fillStack + 8) x.msgPtr (8 * (x.nLanes * (rebuildGp x.p).B))
      rw [hmn]
      exact apart_of (by decide) (by omega) fun q h1 h2 => (C1.region hmr).2 q h2 (hcs q h1)
    · show Apart (stackBelow s1.data fillStack) (fillStack + 8) (reg s1.data .rsi) (8 * (reg s1.data .rdx).toNat)
      rw [hsi, hlen]
      exact apart_of (by decide) (by omega) fun q h1 h2 => C1.tok_stk (hl q h2) (hcs q h1)
    · show Apart x.msgPtr (8 * (x.nLanes * (rebuildGp x.p).B)) (reg s1.data .rsi) (8 * (reg s1.data .rdx).toNat)
      rw [hmn, hsi, hlen]
      exact apart_of (by omega) (by omega) fun q h1 h2 =>
        (C1.at_.use (.inl ⟨_, hmr, h1⟩)).2.2.1 (C1.hands _ (hl q h2))
  have hrd : ∀ q, Q.Rd q → Rd1 D x c m0 γ q := fun q hq => by
    rcases hq with hq | hq | hq | hq
    · exact rd1_wr (wr1_stk (hcs q hq))
    · have hq' : InRange (reg s1.data .rdi) 48 q := hq
      rw [hdi] at hq'
      exact .inl (.inl ⟨_, hsr, hself q hq'⟩)
    · have hq' : InRange x.msgPtr (8 * (x.nLanes * (rebuildGp x.p).B)) q := hq
      rw [hmn] at hq'
      exact .inl (.inl ⟨_, hmr, hq'⟩)
    · have hq' : InRange (reg s1.data .rsi) (8 * (reg s1.data .rdx).toNat) q := hq
      rw [hsi, hlen] at hq'
      exact rd1_wr (wr1_tok (hl q hq'))
  have hwr : ∀ q, Q.Wr q → Wr1 D x c m0 γ q := fun q hq => by
    rcases hq with hq | hq
    · exact wr1_stk (hcs q hq)
    · have hq' : InRange (reg s1.data .rsi) (8 * (reg s1.data .rdx).toNat) q := hq
      rw [hsi, hlen] at hq'
      exact wr1_tok (hl q hq')
  have run := (fill_in C.at_.fill Q hP).accMono hrd hwr
  have es : (⟨Q.m0, Kraken.label! ProverX64V3Clmul.Ntt.Fill.fillLabel⟩ : MachineState) = s1 := by
    show _ = (⟨s1.data, s1.pc⟩ : MachineState)
    rw [hpc]
    rfl
  rw [es] at run
  refine Eventually.monoR (toRun run) fun s ⟨p1, p2, rows, same, saved, df⟩ => ?_
  have hsame : SameOutside s1.data.dmem s.data.dmem fun q =>
      InRange line.1 (8 * (x.rows * 64)) q ∨ scratch s1.data fillStack q := same.mono fun q hq => by
    rcases hq with hq | hq
    · have hq' : InRange (reg s1.data .rsi) (8 * (reg s1.data .rdx).toNat) q := hq
      rw [hsi, hlen] at hq'
      exact .inl hq'
    · exact .inr hq
  refine ⟨p1.trans hret, H.step (fun q hq => saved.2 q (hk1 q hq)) (fun q hq => ?_) (p2.trans ?_) (df.trans hdf) ?_,
    fun r hr l hl' => ?_⟩
  · exact (hsame q fun h => hq (h.symm.imp (fun h => hcs q (BarFix.toRet h)) (hl q))).trans
      (hs1' q fun h => hq (.inl h))
  · show rspOf s1.data + 8#64 = _
    rw [hsp]
    exact fr_add m0 0 8
  · refine Frame.keep hF1 (fun w hw => ?_) fun u _ hu => hsame _ fun h => ?_
    · refine cosL_at (x := x) (m0 := m0) (cell := cellOf D c) (p := line.1) (t := t) (o := o) (i := 0) (j := 0)
        (cosL_sub (octL_sub ?_))
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_append_left _ (by simp [octW])
      · exact taskL_sub hw
    · exact h.elim (fun h => C1.tok_stk (hl _ h) (C1.fr_stk hu))
        (fr_above h0 hrsp0 (Nat.le_refl _) (show 184 + 320 ≤ D.S by omega) hu)
  · have h := rows r (by
      show r < (reg s1.data .rdx).toNat / 64
      rw [hlen, hq0]
      exact hr) l hl'
    have ev : fillWord (stageOf (rebuildGp x.p) x.msgPtr x.msg.size x.nLanes) (ProverX64V3Clmul.Ntt.Fill.msgWord x.msg)
        (reg s1.data .rcx).toNat (reg s1.data .r8).toNat r l =
        (stageFill (rebuildGp x.p) x.msg x.nLanes t o r l).lane.toBitVec := by
      rw [hcx', h8']
      exact fillWord_stageFill _ _ _ _ _ _ _ _ hl'
    have h' : KeccakF.WordAt s.data.dmem (reg s1.data .rsi + BitVec.ofNat 64 (8 * (64 * r + l)))
        (stageFill (rebuildGp x.p) x.msg x.nLanes t o r l).lane.toBitVec := by
      rw [← ev]
      exact h
    rw [hsi, Nat.mul_comm 64 r] at h'
    have eb : (stageFill (rebuildGp x.p) x.msg x.nLanes t o r l).toBytes = (List.range 8).map
        (Sym.byteOf (stageFill (rebuildGp x.p) x.msg x.nLanes t o r l).lane.toBitVec) :=
      NativeRustcX64.Hasher.wordBytes_ofBitVec _
    rw [eb]
    exact h'

/-! ## The lanes -/

/-- **From `Stage::fill`'s return to the first coset.** -/
theorem oct_start (hpc : st.pc = Host.addrOf (k + 153))
    (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 (filW x m0 (cellOf D c) line.1 t o) t o 0 0 st.data)
        (hT : Staged x line.1 t o st.data.dmem) :
    Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe)
        (CosAt D x k ka kf kr kl N0 c m0 γ line len d0 t o 0) st := by
  have C := H.cx
  have hS := C.at_.shape
  have W := C.at_.words
  have hrc := C.recs
  have hself : (x.self, 72) ∈ x.rs := env_rs (by simp)
  have hrs : ∀ p ∈ [(x.self, 72)], RoReg D x c m0 γ st.data.dmem p := fun p hp => by
    rw [List.mem_singleton.mp hp]
    exact C.ro hself (show 0 < 72 by decide)
  have hro : ∀ r, 0 < r → r ≤ [(x.self, 72)].length → r ∈ [1] := fun r h1 h2 => by
    simp only [List.length_cons, List.length_nil] at h2
    rw [List.mem_singleton]
    omega
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data ((fr m0 0, 328) :: [(x.self, 72)]) [1] (fun _ => 0) 0 := ⟨_, rfl⟩
  have hwf : E.WFRo := hE ▸ wf_ro C.stk_fr hrs hro
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (fr m0 0, 0 + 328) := by rw [hE]; rfl
  have f1 : E.load 0 80 8 = BitVec.ofNat 64 o := by
    rw [hE]
    exact H.frame.load rfl (by simp [filW])
  have f2 : E.load 0 64 8 = x.self := by
    rw [hE]
    exact H.frame.load rfl (by simp [filW, bodyW, restW, proW])
  have g1 : E.load 1 8 8 = x.recs := by
    rw [hE]
    exact load_addr (C.word (a := x.self) (r := 72) hself W.recs (by decide))
  have g2 : E.load 1 16 8 = BitVec.ofNat 64 x.cnt := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word (a := x.self) (r := 72) hself W.cnt (by decide))
  have hm : Match E sK st.data := by
    rw [hE] at f2 ⊢
    exact match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨H.rsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial
      ⟨f2.trans (ofInt_zero _), trivial⟩
  have enone : cNoCosetV.eval E = false := by
    show (low .W64 (BinOp.apply .and .W64 (E.load 1 16 8) (E.load 1 16 8)) == low .W64 (BitVec.ofNat 64 0)) = false
    rw [g2]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    have h0 := hS.cntPos
    rw [toNat_ofNat_lt (by omega), BitVec.toNat_ofNat] at this
    omega
  have eend : endV.eval E = x.recAt x.cnt := by
    have e3 : (Sym.bin .add .W64 (.load 1 16 8) (.bin .mul .W64 (.load 1 16 8) (.lit 2))).eval E =
        BitVec.ofNat 64 (3 * x.cnt) := by
      show BinOp.apply .add .W64 (E.load 1 16 8) (BinOp.apply .mul .W64 (E.load 1 16 8) (BitVec.ofNat 64 2)) = _
      rw [g2, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add,
        show x.cnt + x.cnt * 2 = 3 * x.cnt by omega]
    show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W64
      ((Sym.bin .add .W64 (.load 1 16 8) (.bin .mul .W64 (.load 1 16 8) (.lit 2))).eval E) (BitVec.ofNat 64 4)) = _
    rw [e3, g1, ProverX64V3Clmul.Trace.add_apply]
    have e : BinOp.apply .shl .W64 (BitVec.ofNat 64 (3 * x.cnt)) (BitVec.ofNat 64 4) =
        BitVec.ofNat 64 (48 * x.cnt) := by
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 by decide, BitVec.shiftLeft_eq_mul_twoPow]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (BitVec.twoPow 64 4).toNat = 16 by decide,
        Nat.mod_mul_mod, show 3 * x.cnt * 16 = 48 * x.cnt by omega]
    rw [e]
    rfl
  have elane : (Sym.bin .shl .W64 (.load 0 80 8) (.lit 6)).eval E = BitVec.ofNat 64 (64 * o) :=
    ProverX64V3Clmul.Ntt.Transpose.shl6_eval (v := .load 0 80 8) f1
  have r8 : (Sym.ptr 0 8).eval E = fr m0 8 := by
    rw [hE]
    exact fr_add m0 0 8
  obtain ⟨S0, S1, hw, ok, hr⟩ := wK_ok
  have fin : ∀ s : MachineState, Match E S1 s.data → s.pc = Host.addrOf (k + 173) →
      CosAt D x k ka kf kr kl N0 c m0 γ line len d0 t o 0 s := by
    intro s hm' hpc'
    obtain ⟨u1, u2, u3⟩ := leaf_frame (s := 0) hm' hwf (fun u => by rw [fr_add, Nat.zero_add, Nat.zero_add]) hb0 ok
      (by rw [hE0]; exact H.frame) (nw := [(40, BitVec.ofNat 64 (64 * o)), (144, x.recAt x.cnt)]) (fun n hn => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact ⟨(40, _), List.mem_cons_self, rfl, elane⟩
        · exact ⟨(144, endV), by simp, rfl, eend⟩) (fun v hv => .inr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> simp)) rfl
    rw [hE0] at u2 u3
    have hs : SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S) := u3.mono fun q hq => C.frame_stk hq
    have hwd := H.words
    have hwe : x.words = x.rows * 128 := rfl
    refine ⟨hpc', (regs_get hm' hr (r := .rbx) (v := .load 1 8 8) (by simp)).trans (g1.trans ?_), ?_,
      fun r hr' l hl u hu => (hs _ (C.tok_stk (lines_words H.tok ?_))).trans (hT r hr' l hl u hu)⟩
    · exact (BitVec.add_zero _).symm
    · rw [hS.first]
      refine H.step u2 (hs.mono fun q hq => .inl hq)
        ((regs_get hm' hr (r := .rsp) (v := .ptr 0 8) (by simp)).trans r8) (hm'.df.trans (hdE.trans H.df))
        (u1.sub fun w hw => ?_)
      simp only [octL, octW, filW, List.cons_append, List.nil_append, List.mem_cons] at hw ⊢
      rcases hw with h | h | h | h
      · exact .inr (.inr (.inl h))
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
    · rw [ProverAsm.Commit.X64.Keep.length_toBytes] at hu
      rw [off, ProverAsm.Runtime.add_ofNat_add]
      exact ProverAsm.Runtime.inRange_ofLt (by unfold lineBytes; omega)
  subst hE
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial⟩ (rd_ro C.stk_fr hrs) (wr_ro C.stk_fr hro) hpc hm
    ⟨?_, ?_, trivial⟩
  · rintro s ⟨-, ⟨h1, -⟩, -⟩
    exact absurd (enone.symm.trans h1) (by decide)
  · rintro s ⟨hm', -, hpc'⟩
    exact .done _ (fin s hm' hpc')

/-- **After 8 lanes**: the next 8, or the end of the batch. -/
theorem oct_next (hpc : st.pc = Host.addrOf (k + 140)) (ho : o < x.n / 8)
    (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 (octL x m0 (cellOf D c) line.1 t o) t o (x.start x.cnt) 0
        st.data) :
    Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe) (fun s =>
      (o + 1 < x.n / 8 ∧ OctAt D x k ka kf kr kl N0 c m0 γ line len d0 t (o + 1) s) ∨
          (o + 1 = x.n / 8 ∧ s.pc = Host.addrOf (k + 568) ∧
        Loop D x k ka kf kr kl N0 c m0 γ line len d0 (bodyW x m0 (cellOf D c) line.1 t) t (o + 1) 0 0 s.data)) st := by
  have C := H.cx
  have hS := C.at_.shape
  have hn := C.at_.words.n.1
  obtain ⟨hwf, hm, hRd, hWr⟩ := C.fr_only (ret := 0) H.rsp
  have f1 : (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0).load 0 80 8 = BitVec.ofNat 64 o :=
    H.frame.load rfl (by simp [octL, octW])
  have f2 : (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0).load 0 120 8 = BitVec.ofNat 64 (x.n / 8) :=
    H.frame.load rfl (by simp [octL, taskW])
  have enext : (Sym.bin .add .W64 (.load 0 80 8) (.lit 1)).eval (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0) =
      BitVec.ofNat 64 (o + 1) := by
    show BinOp.apply .add .W64 (Env.load _ 0 80 8) (BitVec.ofNat 64 1) = _
    rw [f1, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
  have hcond := eq_eval (b := .load 0 120 8) enext f2 (by omega) (by omega)
  obtain ⟨S0, hw, m1, r1⟩ := wW_ok
  have fin : ∀ s : MachineState, Match (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0) S0 s.data →
      Loop D x k ka kf kr kl N0 c m0 γ line len d0 (taskW x t ++ bodyW x m0 (cellOf D c) line.1 t) t (o + 1) 0 0
          s.data ∧
        reg s.data .r8 = BitVec.ofNat 64 (o + 1) := fun s hm' => by
    have hd : ∀ q, s.data.dmem.get? q = st.data.dmem.get? q := same_leaf hm' hwf m1
    refine ⟨(H.step (fun q hq => by rw [hd]; exact hq) (fun q _ => hd q)
      ((regs_get hm' r1 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (fr_add m0 0 8)) (hm'.df.trans H.df)
      ((Frame.keep H.frame (fun w hw => cosL_at (i := 0) (j := 0) (cosL_sub (octL_sub hw))) fun u _ _ => hd _).sub
        fun w hw => taskL_sub hw)).at_iff fun r hr l _ hp => ?_,
      (regs_get hm' r1 (r := .r8) (v := .bin .add .W64 (.load 0 80 8) (.lit 1)) (by simp)).trans enext⟩
    have hb : r / 2 ^ x.ls < x.start x.cnt := by
      rw [hS.last]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hr
    unfold Prog at hp ⊢
    generalize r / 2 ^ x.ls = a at hb hp ⊢
    generalize r % 2 ^ x.ls = b at hp ⊢
    omega
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial⟩ hRd hWr hpc hm ⟨?_, ?_, trivial⟩
  · rintro s ⟨hm', ⟨h1, -⟩, hpc⟩
    have h1 := hcond.symm.trans h1
    rw [decide_eq_true_iff] at h1
    obtain ⟨a1, -⟩ := fin s hm'
    exact .done _ (.inr ⟨h1, hpc, { a1 with frame := a1.frame.sub fun w hw => bodyW_sub hw }⟩)
  · rintro s ⟨hm', ⟨h1, -⟩, hpc⟩
    have h1 := hcond.symm.trans h1
    rw [decide_eq_false_iff_not] at h1
    obtain ⟨a1, a2⟩ := fin s hm'
    exact .done _ (.inl ⟨by omega, hpc, a2, a1⟩)

/-- **8 lanes**, from 145 to the next 8, or to the end of the batch. -/
theorem oct_run (R : OctAt D x k ka kf kr kl N0 c m0 γ line len d0 t o st) (hlo : c.start ≤ t) (hhi : t < c.stop)
    (ho : o < x.n / 8) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) (fun s => D.stop s ∨
      (o + 1 < x.n / 8 ∧ OctAt D x k ka kf kr kl N0 c m0 γ line len d0 t (o + 1) s) ∨
          (o + 1 = x.n / 8 ∧ s.pc = Host.addrOf (k + 568) ∧
        Loop D x k ka kf kr kl N0 c m0 γ line len d0 (bodyW x m0 (cellOf D c) line.1 t) t (o + 1) 0 0 s.data)) st := by
  have hcp := R.loop.cx.at_.shape.cntPos
  refine (fill_call R hhi ho).bindR fun s1 ⟨h1, h2, h3⟩ => (toRun (oct_start h1 h2 h3)).bindR fun s2 R2 => ?_
  refine (cosets_run hlo hhi ho (x.cnt - 1) 0 s2 (by omega) R2).bindR fun s3 h => ?_
  rcases h with h | ⟨h4, h5⟩
  · exact .done _ (.inl h)
  · exact (toRun (oct_next h4 ho h5)).monoR fun s h => .inr h

/-- **The loop over the lanes**, from lanes `8 o` on. -/
theorem octs_run (hlo : c.start ≤ t) (hhi : t < c.stop) :
    ∀ (n o : Nat) (st : MachineState), o + n + 1 = x.n / 8 → OctAt D x k ka kf kr kl N0 c m0 γ line len d0 t o st →
      Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
          (fun s => D.stop s ∨ (s.pc = Host.addrOf (k + 568) ∧
        Loop D x k ka kf kr kl N0 c m0 γ line len d0 (bodyW x m0 (cellOf D c) line.1 t) t (x.n / 8) 0 0 s.data))
            st := by
  intro n
  induction n with
  | zero =>
    intro o st ho R
    refine (oct_run R hlo hhi (by omega)).monoR fun s h => h.imp_right fun h => ?_
    rcases h with ⟨h, -⟩ | ⟨h, h1, h2⟩
    · omega
    · exact ⟨h1, h ▸ h2⟩
  | succ n ih =>
    intro o st ho R
    refine (oct_run R hlo hhi (by omega)).bindR fun s h => ?_
    rcases h with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact .done _ (.inl h)
    · exact ih (o + 1) s (by omega) h
    · omega

/-! ## The batches -/

/-- **From a batch to its first 8 lanes.** -/
theorem bat_start (R : BatAt D x k ka kf kr kl N0 c m0 γ line len d0 t st) :
    Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe)
        (OctAt D x k ka kf kr kl N0 c m0 γ line len d0 t 0) st := by
  have H := R.loop
  have C := H.cx
  have hS := C.at_.shape
  have hn := C.at_.words.n.1
  have hn8 := hS.n_ge
  have han : (x.aN, 8) ∈ x.rs := env_rs (by simp)
  have hrs : ∀ p ∈ [(x.aN, 8)], RoReg D x c m0 γ st.data.dmem p := fun p hp => by
    rw [List.mem_singleton.mp hp]
    exact C.ro han (show 0 < 8 by decide)
  have hro : ∀ r, 0 < r → r ≤ [(x.aN, 8)].length → r ∈ [1] := fun r h1 h2 => by
    simp only [List.length_cons, List.length_nil] at h2
    rw [List.mem_singleton]
    omega
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data ((fr m0 0, 328) :: [(x.aN, 8)]) [1] (fun _ => 0) 0 := ⟨_, rfl⟩
  have hwf : E.WFRo := hE ▸ wf_ro C.stk_fr hrs hro
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (fr m0 0, 0 + 328) := by rw [hE]; rfl
  have f1 : E.load 0 56 8 = BitVec.ofNat 64 t := by
    rw [hE]
    exact H.frame.load rfl (by simp [bodyW])
  have f2 : E.load 0 112 8 = x.aN := by
    rw [hE]
    exact H.frame.load rfl (by simp [bodyW, restW, proW])
  have g1 : E.load 1 0 8 = BitVec.ofNat 64 x.n := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.aN) (r := 8) han C.at_.words.n (by decide))
  have hm : Match E sO st.data := by
    rw [hE] at f2 ⊢
    exact match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨H.rsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial
      ⟨f2.trans (ofInt_zero _), trivial⟩
  have eoct : octsV.eval E = BitVec.ofNat 64 (x.n / 8) := by
    show BinOp.apply .shr .W64 (E.load 1 0 8) (BitVec.ofNat 64 3) = _
    rw [g1]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 x.n >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt hn, Nat.shiftRight_eq_div_pow, toNat_ofNat_lt (by omega)]
  have eres : res0V.eval E = BitVec.ofNat 64 (8 * t) := by
    show BinOp.apply .mul .W64 (E.load 0 56 8) (BitVec.ofNat 64 8) = _
    rw [f1, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]
  have ew : ∀ a : Nat, (resV a).eval E = BitVec.ofNat 64 ((8 * t + a) * x.n) := fun a => by
    show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (res0V.eval E) (BitVec.ofNat 64 a)) (E.load 1 0 8) = _
    rw [eres, g1, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, ProverX64V3Clmul.Trace.mul_apply]
  have ew0 : (Sym.bin .mul .W64 res0V (.load 1 0 8)).eval E = BitVec.ofNat 64 (8 * t * x.n) := by
    show BinOp.apply .mul .W64 (res0V.eval E) (E.load 1 0 8) = _
    rw [eres, g1, ProverX64V3Clmul.Trace.mul_apply]
  have hcond := eq_eval (b := .lit 0) (v := 0) eoct rfl (by omega) (by decide)
  have r8 : (Sym.ptr 0 8).eval E = fr m0 8 := by
    rw [hE]
    exact fr_add m0 0 8
  obtain ⟨S0, S1, hw, ok, hr⟩ := wO_ok
  have fin : ∀ s : MachineState, Match E S1 s.data → s.pc = Host.addrOf (k + 145) →
      OctAt D x k ka kf kr kl N0 c m0 γ line len d0 t 0 s := by
    intro s hm' hpc'
    obtain ⟨u1, u2, u3⟩ := leaf_frame (s := 0) hm' hwf (fun u => by rw [fr_add, Nat.zero_add, Nat.zero_add]) hb0 ok
      (by rw [hE0]; exact H.frame) (nw := taskW x t) (fun n hn => by
        simp only [taskW, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨(120, octsV), by simp [taskWs], rfl, eoct⟩
        · exact ⟨(136, res0V), by simp [taskWs], rfl, eres⟩
        · exact ⟨(232, .bin .mul .W64 res0V (.load 1 0 8)), by simp [taskWs], rfl, ew0⟩
        · exact ⟨(224, resV 1), by simp [taskWs], rfl, ew 1⟩
        · exact ⟨(216, resV 2), by simp [taskWs], rfl, ew 2⟩
        · exact ⟨(208, resV 3), by simp [taskWs], rfl, ew 3⟩
        · exact ⟨(200, resV 4), by simp [taskWs], rfl, ew 4⟩
        · exact ⟨(192, resV 5), by simp [taskWs], rfl, ew 5⟩
        · exact ⟨(184, resV 6), by simp [taskWs], rfl, ew 6⟩
        · exact ⟨(176, resV 7), by simp [taskWs], rfl, ew 7⟩) (fun v hv => .inr (by
        simp only [taskWs, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [taskW])) rfl
    rw [hE0] at u2 u3
    exact ⟨hpc', regs_get hm' hr (r := .r8) (v := .lit 0) (by simp),
        H.step u2 (u3.mono fun q hq => .inl (C.frame_stk hq))
      ((regs_get hm' hr (r := .rsp) (v := .ptr 0 8) (by simp)).trans r8) (hm'.df.trans (hdE.trans H.df)) u1⟩
  subst hE
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial⟩ (rd_ro C.stk_fr hrs) (wr_ro C.stk_fr hro) R.pc hm
    ⟨?_, ?_, trivial⟩
  · rintro s ⟨-, ⟨h1, -⟩, -⟩
    have h1 := hcond.symm.trans h1
    rw [decide_eq_true_iff] at h1
    omega
  · rintro s ⟨hm', -, hpc'⟩
    exact .done _ (fin s hm' hpc')

/-- **After a batch**: the next one, or the end. -/
theorem bat_next (hpc : st.pc = Host.addrOf (k + 568)) (hhi : t < c.stop)
    (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 (bodyW x m0 (cellOf D c) line.1 t) t (x.n / 8) 0 0 st.data) :
    Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe) (fun s =>
      (t + 1 < c.stop ∧ BatAt D x k ka kf kr kl N0 c m0 γ line len d0 (t + 1) s) ∨
          (t + 1 = c.stop ∧ s.pc = Host.addrOf (k + 575) ∧
        reg s.data .r14 = cellOf D c ∧
        Loop D x k ka kf kr kl N0 c m0 γ line len d0 (bodyW x m0 (cellOf D c) line.1 (t + 1)) (t + 1) 0 0 0 s.data))
            st := by
  have C := H.cx
  have hS := C.at_.shape
  have hn8 := hS.n8
  have hstop : c.stop < 2 ^ 64 := by rw [← C.pre.hi]; exact (reg m0 .rdx).isLt
  obtain ⟨hwf, hm, hRd, hWr⟩ := C.fr_only (ret := 0) H.rsp
  have f1 : (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0).load 0 56 8 = BitVec.ofNat 64 t :=
    H.frame.load rfl (by simp [bodyW])
  have f2 : (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0).load 0 72 8 = BitVec.ofNat 64 c.stop := by
    rw [← C.pre.stop]
    exact H.frame.load rfl (by simp [bodyW, restW, proW])
  have f3 : (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0).load 0 16 8 = cellOf D c :=
    H.frame.load rfl (by simp [bodyW, restW])
  have enext : (Sym.bin .add .W64 (.load 0 56 8) (.lit 1)).eval (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0) =
      BitVec.ofNat 64 (t + 1) := by
    show BinOp.apply .add .W64 (Env.load _ 0 56 8) (BitVec.ofNat 64 1) = _
    rw [f1, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
  have hcond := eq_eval (b := .load 0 72 8) enext f2 (by omega) hstop
  obtain ⟨S0, hw, ok, r1⟩ := wY_ok
  have fin : ∀ s : MachineState, Match (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0) S0 s.data →
      Loop D x k ka kf kr kl N0 c m0 γ line len d0 (bodyW x m0 (cellOf D c) line.1 (t + 1)) (t + 1) 0 0 0 s.data ∧
        reg s.data .r14 = cellOf D c := fun s hm' => by
    obtain ⟨u1, u2, u3⟩ := leaf_frame (s := 0) hm' hwf (fun u => by rw [fr_add, Nat.zero_add, Nat.zero_add]) rfl ok
      (H.frame.sub (ws' := restW x m0 (cellOf D c) line.1) fun w hw => List.mem_cons_of_mem _ hw)
      (nw := [(56, BitVec.ofNat 64 (t + 1))])
      (fun n hn => ⟨_, List.mem_cons_self, (by rw [List.mem_singleton.mp hn]; rfl), by
        rw [List.mem_singleton.mp hn]; exact enext⟩)
      (fun v hv => .inr ⟨_, List.mem_cons_self, by rw [List.mem_singleton.mp hv]; rfl⟩) rfl
    refine ⟨(H.step u2 (u3.mono fun q hq => .inl (C.frame_stk hq))
      ((regs_get hm' r1 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (fr_add m0 0 8)) (hm'.df.trans H.df) u1).at_iff
        fun r hr l hl hp => ?_, (regs_get hm' r1 (r := .r14) (v := .load 0 16 8) (by simp)).trans f3⟩
    unfold Prog at hp ⊢
    generalize r / 2 ^ x.ls = a at hp ⊢
    generalize r % 2 ^ x.ls = b at hp ⊢
    omega
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial⟩ hRd hWr hpc hm ⟨?_, ?_, trivial⟩
  · rintro s ⟨hm', ⟨h1, -⟩, hpc⟩
    have h1 : (!(SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 56 8) (.lit 1)) (.load 0 72 8)).eval _) = true := h1
    rw [hcond, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact .done _ (.inl ⟨by omega, hpc, (fin s hm').1⟩)
  · rintro s ⟨hm', ⟨h1, -⟩, hpc⟩
    have h1 : (!(SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 56 8) (.lit 1)) (.load 0 72 8)).eval _) = false := h1
    rw [hcond, Bool.not_eq_false', decide_eq_true_iff] at h1
    exact .done _ (.inr ⟨h1, hpc, (fin s hm').2, (fin s hm').1⟩)

/-- **The loop over the claim's batches**, from batch `t`. -/
theorem tasks_run : ∀ (n t : Nat) (st : MachineState), t + n + 1 = c.stop → c.start ≤ t →
    BatAt D x k ka kf kr kl N0 c m0 γ line len d0 t st →
      Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
          (fun s => D.stop s ∨ (s.pc = Host.addrOf (k + 575) ∧ reg s.data .r14 = cellOf D c ∧
        Loop D x k ka kf kr kl N0 c m0 γ line len d0 (bodyW x m0 (cellOf D c) line.1 c.stop) c.stop 0 0 0 s.data))
            st := by
  intro n
  induction n with
  | zero =>
    intro t st ht hlo R
    have hn8 := R.loop.cx.at_.shape.n_ge
    refine (toRun (bat_start R)).bindR fun s1 R1 => ?_
    refine (octs_run hlo (by omega) (x.n / 8 - 1) 0 s1 (by omega) R1).bindR fun s2 h => ?_
    rcases h with h | ⟨h1, h2⟩
    · exact .done _ (.inl h)
    refine (toRun (bat_next h1 (by omega) h2)).monoR fun s3 h => .inr ?_
    rcases h with ⟨h, -⟩ | ⟨h, h3, h4, h5⟩
    · omega
    · exact ⟨h3, h4, h ▸ h5⟩
  | succ n ih =>
    intro t st ht hlo R
    have hn8 := R.loop.cx.at_.shape.n_ge
    refine (toRun (bat_start R)).bindR fun s1 R1 => ?_
    refine (octs_run hlo (by omega) (x.n / 8 - 1) 0 s1 (by omega) R1).bindR fun s2 h => ?_
    rcases h with h | ⟨h1, h2⟩
    · exact .done _ (.inl h)
    refine (toRun (bat_next h1 (by omega) h2)).bindR fun s3 h => ?_
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact ih (t + 1) s3 (by omega) (by omega) h
    · omega

end

end

#guard_axioms fill_call
#guard_axioms tasks_run

end ProverX64V3Clmul.Ntt.Rebuild
