module

public import ProverAsm.Runtime.X64.Hrk.Device
public import ProverAsm.Runtime.X64.OnceRuns
import all ProverAsm.Runtime.X64.Hrk.CalleeWalks

/-!
# `OnceLock<File>::initialize` for `getrandom::DEVICE`

`init_ok`: from `DEVICE`'s word `3`, the function runs `Once::call` with its closure (`Dev.dev_ok`) and returns RAX `0`
with `DEVICE`'s word `0`, or RAX an error. `Once::call`'s contract is `OnceCallContSpec`, a hypothesis here.
-/

namespace ProverAsm.Runtime.Hrk.Init

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit (Runs)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Isa.ErrorError (code jumpTargets)

@[expose] public section

/-- **The function's writes**: its stack, `DEVICE`, `OS_FUNCTIONS`. -/
def Wi [Kraken.Labels] (S : Nat) (mi : MachineData) (p : BitVec 64) : Prop :=
  scratch mi S p ∨ InRange (la hrkDevice) 8 p ∨ InRange (la hrkOsFunctions) 8 p

/-- **The return**: RAX `0` with the file open, or an error, then with `open64`'s failure. -/
def Post [Kraken.Labels] (V : Seen) (e : BitVec 64) (rt : Runtime) (S : Nat) (σ : RtState) (mi m : MachineData) :
    Prop :=
  (∃ σ', Run rt σ σ' (Wi S mi) mi m) ∧ (∀ r, calleeSaved r = true → m.regs.get64 r = mi.regs.get64 r) ∧
    m.df = false ∧ (reg m .rax = 0#64 ∧ WordAt m.dmem (la hrkDevice) 4 0 ∨ reg m .rax ≠ 0#64 ∧
      (PathMaskAt mi.dmem → OpenFailed V e))

/-- What the function's run reaches. -/
def Goal [Host] (N : MachineState → Prop) (V : Seen) (e : BitVec 64) (rt : Runtime) (S : Nat) (σ : RtState) (mi : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf mi ∧ rspOf st.data = rspOf mi + 8#64 ∧ Post V e rt S σ mi st.data) ∨ N st

/-- **The state at the call of `Once::call`**, from the function's entry `mi`. -/
structure AtOnce [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (mi m : MachineData) : Prop where
  run : Run rt σ σ (scratch mi S) mi m
  rsp : reg m .rsp = sa mi 64
  rbp : reg m .rbp = sa mi 8
  rdi : reg m .rdi = la hrkDevice
  rsi : reg m .rsi = sa mi 32
  rdx : reg m .rdx = la hrkDeviceVtable
  df : m.df = false
  slot : WordAt m.dmem (sa mi 48) 8 (la hrkDevice + 4#64).toNat
  err : WordAt m.dmem (sa mi 40) 8 (sa mi 24).toNat
  cap : WordAt m.dmem (sa mi 32) 8 (sa mi 48).toNat
  err0 : WordAt m.dmem (sa mi 24) 8 0
  rbx : WordAt m.dmem (sa mi 16) 8 (reg mi .rbx).toNat
  rbp0 : WordAt m.dmem (sa mi 8) 8 (reg mi .rbp).toNat
  ret : WordAt m.dmem (sa mi 0) 8 (retOf mi).toBitVec.toNat
  dev : WordAt m.dmem (la hrkDevice) 4 3
  keep : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg m r = reg mi r

end

public section

section
variable [Kraken.Labels] {V : Seen} {e : BitVec 64} {rt : Runtime} {S S1 : Nat} {σ σ' : RtState} {mi m m1 m2 m' : MachineData}

theorem dev_mem : (la hrkDevice, 8) ∈ hrkWrites := by simp [hrkWrites, getrandomStatics, hrkDevice]

theorem Wi.ok (hB : Base rt S σ mi) {p : BitVec 64} (h : Wi S mi p) : scratchRet mi S p ∨ Stat p :=
  h.imp hB.scr fun h ↦ h.elim (fun h ↦ ⟨_, dev_mem, h⟩) fun h ↦ ⟨(la hrkOsFunctions, 8), by simp [hrkWrites], h⟩

theorem dev4_dev8 {p : BitVec 64} (h : InRange (la hrkDevice) 4 p) :
    InRange (la hrkDevice) 8 p := by
  unfold InRange at h ⊢
  omega

omit [Kraken.Labels] in
theorem sa_sub {a b : Nat} : sa mi a - BitVec.ofNat 64 b = sa mi (a + b) := by
  unfold sa
  rw [BitVec.sub_sub, BitVec.ofNat_add]

/-- **`Once::call`'s precondition.** -/
theorem once_pre (hB : Base rt S σ mi) (hS : 64 + (S1 + onceFrame) ≤ S) (h : AtOnce rt S σ mi m) :
    OncePre rt S1 σ (Kraken.label! hrkDeviceClosure) m := by
  have hb : Base rt (S1 + onceFrame) σ m :=
    hB.step h.run (fun _ hp ↦ .inl (hB.scr hp)) (j := 64) h.rsp hS (by decide) h.df
  obtain ⟨-, hdn, hds⟩ := hb.st _ dev_mem
  have hdb : ∀ p, InRange (la hrkDevice) 4 p → ¬ σ.own p ∧ ¬ scratchRet m (S1 + onceFrame) p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off (dev4_dev8 hp)
    exact (hds i hi).symm
  have hdn4 : NoWrap (la hrkDevice) 4 := by
    unfold NoWrap at hdn ⊢
    simp only at hdn
    omega
  have hvm : (la hrkDeviceVtable + 32#64, 8) ∈ hrkReads := by simp [hrkReads]
  have hvn := (hb.reg _ (List.mem_append_right _ hvm)).1
  have hem : (gotAddr "__errno_location", 8) ∈ hrkReads := by simp [hrkReads, hrkLibcSyms]
  have hen := (hb.reg _ (List.mem_append_right _ hem)).1
  refine ⟨hb.rt, hb.df, hb.img.1, .inl ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨?_, hen, fun i hi ↦ (hb.read_ok hem hi).2.1⟩, ?_⟩ <;>
    try first
    | rw [h.rdi]
    | rw [h.rdx]
  · exact h.dev
  · exact hdn4
  · exact hdb
  · exact fun l hl i hi hin ↦ hb.img.2.1 _ dev_mem l hl i hi (dev4_dev8 hin)
  · exact hb.vt
  · exact hvn
  · rw [h.rdx]
    intro p hp
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    have hr := hb.read_ok hvm hi
    refine ⟨hr.2.1, fun hin ↦ hr.2.2 ⟨_, dev_mem, ?_⟩⟩
    exact dev4_dev8 hin
  · exact (hb.slots _ (by simp [hrkLibcSyms])).1
  · have ha : Apart (la hrkDevice) 8 (gotAddr "__errno_location") 8 := hb.rap _ dev_mem _ hem
    unfold Apart at ha ⊢
    omega

/-- **The closure's entry**, and what `Once::call` wrote before it. -/
theorem to_closure (hB : Base rt S σ mi) (hS : 176 ≤ S) (h : AtOnce rt S σ mi m)
    (hc : OnceStateCallback rt S1 σ m m1) :
    Dev.Pre rt S σ mi m1 ∧ Run rt σ σ (fun p ↦ InRange (sa mi 176) 112 p ∨ InRange (la hrkDevice) 4 p) m m1 := by
  obtain ⟨⟨-, -, hrdi, hdf, hk, hs, hrt⟩, hrsi, hw0, hrsp⟩ := hc
  have h1 := hB.rt.1.1
  have hrm : rspOf m = sa mi 64 := h.rsp
  have hfr : rspOf m - BitVec.ofNat 64 onceFrame = sa mi 176 := by rw [hrm, sa_sub]; rfl
  have hst : onceStateAt m = sa mi 136 := by
    unfold onceStateAt
    rw [hrm]
    exact sa_sub (a := 64) (b := 72)
  have hs' : SameOutside m.dmem m1.dmem (fun p ↦ InRange (sa mi 176) 112 p ∨ InRange (la hrkDevice) 4 p) :=
    fun p hp ↦ hs p fun h' ↦ hp (by
      unfold onceFrameAt at h'
      rw [hfr, h.rdi] at h'
      exact h')
  have hW : ∀ p, (InRange (sa mi 176) 112 p ∨ InRange (la hrkDevice) 4 p) → scratchRet mi S p ∨ Stat p :=
    fun p hp ↦ hp.imp (fun hp ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_off hp
      exact (sa_byte hB hS (by omega)).2) fun hp ↦ ⟨_, dev_mem, dev4_dev8 hp⟩
  have hr : Run rt σ σ (fun p ↦ InRange (sa mi 176) 112 p ∨ InRange (la hrkDevice) 4 p) m m1 :=
    Run.of_writes h.run.rtAt hk hs' (fun p hp ↦ hB.wr_own (hW p hp))
      (fun p hp ↦ h.run.kept p (hB.wr_map (hW p hp)) (hB.wr_own (hW p hp))) (fun l hl i hi hp ↦ hB.wr_got l hl i hi (hW _ hp))
      (hB.os_same hs' fun p hp ↦ hp.elim (fun hp ↦ by
        obtain ⟨i, hi, rfl⟩ := inRange_off hp
        exact hB.os_scr (sa_byte hB hS (by omega)).2) fun hp ↦ hB.os_dev (dev4_dev8 hp))
  have kw : ∀ {n len v : Nat}, n < 64 + 1 → len ≤ n → WordAt m.dmem (sa mi n) len v →
      WordAt m1.dmem (sa mi n) len v := fun {n _ _} hn hl hw ↦
    sa_word hB h.run hr (by omega) (by omega) hw fun i hi hx ↦ by
      obtain ⟨h5, h6⟩ := sa_byte hB (n := n) (i := i) (by omega) (by omega)
      rcases hx with hx | hx
      · obtain ⟨j, hj, hp⟩ := inRange_off hx
        have := congrArg BitVec.toNat hp
        rw [h5, (sa_byte hB (n := 176) (i := j) hS (by omega)).1] at this
        omega
      · exact (hB.stat_ok ⟨_, dev_mem, dev4_dev8 hx⟩).2.2 h6
  refine ⟨⟨hB, (h.run.mono fun p hp ↦ .inl (hB.scr hp)).trans (hr.mono hW), ?_, hrdi.trans h.rsi, hrsi.trans hst, hdf,
    kw (by decide) (by decide) h.slot, kw (by decide) (by decide) h.err, kw (by decide) (by decide) h.cap,
    kw (by decide) (by decide) h.err0, by rw [← hst]; exact hw0⟩, hr⟩
  show rspOf m1 = _
  rw [hrsp, hrm]
  exact sa_sub (a := 64) (b := 112)

/-- **The closure's return is one `Once::call` takes.** -/
theorem closure_ret (hB : Base rt S σ mi) (hS : 640 ≤ S) (h : AtOnce rt S σ mi m)
    (hc : OnceStateCallback rt S1 σ m m1) (hp : Dev.Post V e rt S σ mi m1 m2) : ∃ w, OnceStateReturn σ w m m1 m2 := by
  obtain ⟨hpre, -⟩ := to_closure hB (by omega) h hc
  obtain ⟨⟨σ', hr⟩, hsv, hdf, w, hw, -⟩ := hp
  have hso : SavedOff σ.own m1 m2 := ⟨hsv, hr.keptOff⟩
  have h1 := hB.rt.1.1
  have hrm : rspOf m = sa mi 64 := h.rsp
  have hrm1 : rspOf m1 = sa mi 176 := hpre.rsp
  have hst : onceStateAt m = sa mi 136 := by
    unfold onceStateAt
    rw [hrm]
    exact sa_sub (a := 64) (b := 72)
  have hl : (rspOf m - rspOf m1).toNat + 8 = 120 := by
    have h3 := sa_nat hB (n := 64) (by omega)
    have h4 := sa_nat hB (n := 176) (by omega)
    rw [hrm, hrm1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h3, h4]
    omega
  refine ⟨w, hso, hdf, fun p hp ↦ ?_, by rw [hst]; exact hw, hr.hole⟩
  rw [hl, hrm1, hst, h.rdi] at hp
  have hW : scratchRet mi S p ∨ Stat p := by
    rcases hp with ⟨hp, -⟩ | hp
    · obtain ⟨i, hi, rfl⟩ := inRange_off hp
      exact .inl (sa_byte hB (by omega) (by omega)).2
    · exact .inr ⟨_, dev_mem, dev4_dev8 hp⟩
  refine hr.get_eq (hpre.run.kept p (hB.wr_map hW) (hB.wr_own hW)) (hpre.run.not_own (hB.wr_map hW) (hB.wr_own hW)) fun hd ↦ ?_
  rcases hp with ⟨hp, hns⟩ | hp
  · obtain ⟨i, hi, rfl⟩ := inRange_off hp
    obtain ⟨h5, h6⟩ := sa_byte hB (n := 176) (i := i) (by omega) (by omega)
    rcases hd with hd | hd | hd | hd | hd
    · rw [h5] at hd
      omega
    · obtain ⟨j, hj, hq⟩ := inRange_off hd
      have := congrArg BitVec.toNat hq
      rw [h5, (sa_byte hB (n := 48) (i := j) (by omega) (by omega)).1] at this
      omega
    · obtain ⟨j, hj, hq⟩ := inRange_off hd
      exact (hB.stat_ok ((Dev.dev_nat hB).2 j hj)).2.2 (hq ▸ h6)
    · exact (hB.stat_ok (Dev.os_stat hd)).2.2 h6
    · exact hns hd
  · have hoff := (hB.stat_ok ⟨_, dev_mem, dev4_dev8 hp⟩).2.2
    have hdn := (hB.st _ dev_mem).2.1
    have hdn4 : NoWrap (la hrkDevice) 4 := by
      unfold NoWrap at hdn ⊢
      simp only at hdn
      omega
    rcases hd with hd | hd | hd | hd | hd
    · exact hoff (by
        rw [scratchRet_iff h1 hB.rt.1.2.1]
        omega)
    · obtain ⟨j, hj, rfl⟩ := inRange_off hd
      exact hoff (sa_byte hB (by omega) (by omega)).2
    · rw [Sym.inRange_iff (Dev.dev_nat hB).1] at hd
      rw [Sym.inRange_iff hdn4] at hp
      unfold NoWrap at hdn
      rw [toNat_add_of_lt (by simp only at hdn; omega)] at hd
      omega
    · have ha : Apart (la hrkDevice) 8 (la hrkOsFunctions) 8 := by
        have := hB.wap
        simp only [hrkWrites, getrandomStatics, List.cons_append, List.nil_append, List.pairwise_cons] at this
        exact this.1 (la hrkOsFunctions, 8) (by simp)
      exact not_inRange_of_apart hdn (hB.st (la hrkOsFunctions, 8) (by simp [hrkWrites])).2.1 ha (dev4_dev8 hp) hd
    · obtain ⟨j, hj, rfl⟩ := inRange_off hd
      exact hoff (sa_byte hB (by omega) (by omega)).2

/-- **After `Once::call`**: the whole run, the frame's words, `DEVICE`'s word with the error. -/
theorem after_once (hB : Base rt S σ mi) (hS : 64 + (S1 + onceFrame) ≤ S) (hS2 : 640 ≤ S) (h : AtOnce rt S σ mi m)
    (hp : OnceStatePost rt S1 σ (fun _ m1 m2 ↦ Dev.Post V e rt S σ mi m1 m2) m m') :
    (∃ σ', Run rt σ σ' (Wi S mi) mi m') ∧ WordAt m'.dmem (sa mi 16) 8 (reg mi .rbx).toNat ∧
      WordAt m'.dmem (sa mi 8) 8 (reg mi .rbp).toNat ∧ WordAt m'.dmem (sa mi 0) 8 (retOf mi).toBitVec.toNat ∧
      ∃ v : BitVec 64, WordAt m'.dmem (sa mi 24) 8 v.toNat ∧ (v = 0#64 ∧ WordAt m'.dmem (la hrkDevice) 4 0 ∨ v ≠ 0#64 ∧
        (PathMaskAt mi.dmem → OpenFailed V e)) := by
  have h1 := hB.rt.1.1
  have h2 := hB.rt.1.2.1
  obtain ⟨-, -, h3, -, -⟩ := hp
  obtain ⟨m1, m2, w, hc, hret, hpost, hk, hdw, hs⟩ := h3 (by rw [h.rdi]; exact h.dev)
  obtain ⟨hpre, hr1⟩ := to_closure hB (by omega) h hc
  obtain ⟨⟨σ', hr2⟩, -, -, w', hw', hres⟩ := hpost
  have hrm : rspOf m = sa mi 64 := h.rsp
  have hst : onceStateAt m = sa mi 136 := by
    unfold onceStateAt
    rw [hrm]
    exact sa_sub (a := 64) (b := 72)
  have hww : w' = w := by
    have := hret.2.2.2.1
    rw [hst] at this
    exact hw'.2.symm.trans this.2
  subst hww
  -- The writes after the closure.
  have hWm : ∀ p, scratch m (S1 + onceFrame) p → (rspOf mi).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf mi).toNat - 64 :=
    fun p hp ↦ by
      rw [scratch_iff (by rw [hrm, sa_nat hB (by omega)]; omega), hrm, sa_nat hB (by omega)] at hp
      omega
  have hlow : ∀ p : BitVec 64, (rspOf mi).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf mi).toNat → Wi S mi p := fun p hp ↦
    .inl (by rw [scratch_iff h1]; omega)
  have hs3 : SameOutside m2.dmem m'.dmem
      (fun p ↦ InRange (la hrkDevice) 4 p ∨ scratch m (S1 + onceFrame) p) := by
    rw [h.rdi] at hs
    exact hs
  have hW3 : ∀ p, (InRange (la hrkDevice) 4 p ∨ scratch m (S1 + onceFrame) p) → Wi S mi p := fun p hp ↦
    hp.elim (fun hp ↦ .inr (.inl (dev4_dev8 hp))) fun hp ↦ hlow p (by have := hWm p hp; omega)
  have hall2 := hpre.run.trans (hr2.mono fun p hp ↦ hp.ok hB hS2)
  have hr3 : Run rt σ' σ' (fun p ↦ InRange (la hrkDevice) 4 p ∨ scratch m (S1 + onceFrame) p) m2 m' :=
    Run.of_writes hr2.rtAt hk hs3
      (fun p hp ↦ hall2.not_own (hB.wr_map ((hW3 p hp).ok hB)) (hB.wr_own ((hW3 p hp).ok hB)))
      (fun p hp ↦ hall2.kept p (hB.wr_map ((hW3 p hp).ok hB)) (hB.wr_own ((hW3 p hp).ok hB))) (fun l hl i hi hp ↦ hB.wr_got l hl i hi ((hW3 _ hp).ok hB))
      (hB.os_same hs3 fun p hp ↦ hp.elim (fun hp ↦ hB.os_dev (dev4_dev8 hp)) fun hp ↦
        hB.os_scr (hB.scr (by rw [scratch_iff h1]; have := hWm p hp; omega)))
  have hW2 : ∀ p, Dev.Wd S mi p → Wi S mi p := fun p hp ↦ by
    rcases hp with hp | hp | hp | hp | hp
    · exact hlow p (by omega)
    · obtain ⟨i, hi, rfl⟩ := inRange_off hp
      exact hlow _ (by rw [(sa_byte hB (by omega) (by omega)).1]; omega)
    · obtain ⟨i, hi, rfl⟩ := inRange_off hp
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_add]
      exact .inr (.inl (inRange_at (hB.st _ dev_mem).2.1 (by omega)))
    · exact .inr (.inr hp)
    · obtain ⟨i, hi, rfl⟩ := inRange_off hp
      exact hlow _ (by rw [(sa_byte hB (by omega) (by omega)).1]; omega)
  have hW1 : ∀ p, (InRange (sa mi 176) 112 p ∨ InRange (la hrkDevice) 4 p) → Wi S mi p := fun p hp ↦
    hp.elim (fun hp ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_off hp
      exact hlow _ (by rw [(sa_byte hB (by omega) (by omega)).1]; omega)) fun hp ↦ .inr (.inl (dev4_dev8 hp))
  -- The frame's top is not written.
  have top : ∀ (p : BitVec 64), Wi S mi p → ¬ Stat p → p.toNat < (rspOf mi).toNat := fun p hp hn ↦ by
    rcases hp with hp | hp | hp
    · rw [scratch_iff h1] at hp
      omega
    · exact absurd ⟨_, dev_mem, hp⟩ hn
    · exact absurd (Dev.os_stat hp) hn
  have kw : ∀ {n v : Nat}, n ≤ 16 → WordAt m.dmem (sa mi n) 8 v → WordAt m'.dmem (sa mi n) 8 v := fun {n _} hn hw ↦ by
    have hb : ∀ i < 8, (sa mi n + BitVec.ofNat 64 i).toNat = (rspOf mi).toNat - n + i ∧ _ := fun i hi ↦
      sa_byte hB (n := n) (i := i) (by omega) (by omega)
    have ns : ∀ i < 8, ¬ Stat (sa mi n + BitVec.ofNat 64 i) := fun i hi hs ↦ (hB.stat_ok hs).2.2 (hb i hi).2
    have w1 := sa_word hB h.run hr1 (by omega) (by omega) hw fun i hi hx ↦ by
      rcases hx with hx | hx
      · obtain ⟨j, hj, hq⟩ := inRange_off hx
        have := congrArg BitVec.toNat hq
        rw [(hb i hi).1, (sa_byte hB (n := 176) (i := j) (by omega) (by omega)).1] at this
        omega
      · exact ns i hi ⟨_, dev_mem, dev4_dev8 hx⟩
    have w2 := sa_word hB hpre.run hr2 (by omega) (by omega) w1 fun i hi hx ↦ by
      rcases hx with hx | hx | hx | hx | hx
      · rw [(hb i hi).1] at hx
        omega
      · obtain ⟨j, hj, hq⟩ := inRange_off hx
        have := congrArg BitVec.toNat hq
        rw [(hb i hi).1, (sa_byte hB (n := 48) (i := j) (by omega) (by omega)).1] at this
        omega
      · obtain ⟨j, hj, hq⟩ := inRange_off hx
        exact ns i hi (hq ▸ (Dev.dev_nat hB).2 j hj)
      · exact ns i hi (Dev.os_stat hx)
      · obtain ⟨j, hj, hq⟩ := inRange_off hx
        have := congrArg BitVec.toNat hq
        rw [(hb i hi).1, (sa_byte hB (n := 136) (i := j) (by omega) (by omega)).1] at this
        omega
    exact sa_word hB hall2 hr3 (by omega) (by omega) w2 fun i hi hx ↦ by
      rcases hx with hx | hx
      · exact ns i hi ⟨_, dev_mem, dev4_dev8 hx⟩
      · have := hWm _ hx
        rw [(hb i hi).1] at this
        omega
  have ke : ∀ {v : Nat}, WordAt m2.dmem (sa mi 24) 8 v → WordAt m'.dmem (sa mi 24) 8 v := fun hw ↦
    sa_word hB hall2 hr3 (by omega) (by omega) hw fun i hi hx ↦ by
      obtain ⟨h5, h6⟩ := sa_byte hB (n := 24) (i := i) (by omega) (by omega)
      rcases hx with hx | hx
      · exact (hB.stat_ok ⟨_, dev_mem, dev4_dev8 hx⟩).2.2 h6
      · have := hWm _ hx
        rw [h5] at this
        omega
  refine ⟨⟨σ', ((h.run.mono fun p hp ↦ .inl hp).trans (hr1.mono hW1)).trans ((hr2.mono hW2).trans (hr3.mono hW3))⟩,
    kw (by decide) h.rbx, kw (by decide) h.rbp0, kw (by decide) h.ret, ?_⟩
  rw [h.rdi] at hdw
  rcases hres with ⟨rfl, hz⟩ | ⟨v, hv, hz, hf⟩
  · exact ⟨0#64, ke hz, .inl ⟨rfl, hdw⟩⟩
  · exact ⟨v, ke hz, .inr ⟨hv, hf⟩⟩

end

section
variable [Host] {N : MachineState → Prop} {On : MachineState → Prop} {V : Seen} {rt : Runtime} {R : Retries rt} {Cm : CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} {S S0 : Nat} {σ : RtState} {mi : MachineData} {e : BitVec 64}
  {k kd ko ki : Nat}

/-- **To the call of `Once::call`.** -/
theorem to_once (hS : 64 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 0))
    (hB : Base rt S σ st.data) (hdev : WordAt st.data.dmem (la hrkDevice) 4 3) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Kraken.label! onceCallLabel → retOf st'.data = Host.addrOf (k + 26) →
      AtOnce rt S σ st.data st'.data → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have h1 := hB.rt.1.1
  have h2 := hB.rt.1.2.1
  obtain ⟨hdm, hdn, hds⟩ := hB.st _ dev_mem
  have hfn : NoWrap (sa st.data 64) 72 := by
    unfold NoWrap
    rw [sa_nat hB hS]
    omega
  have hap : Apart (sa st.data 64) 72 (la hrkDevice) 8 :=
    apart_of_off (by decide) (by decide) hfn hdn fun i hi hin ↦
      (hB.stat_ok ⟨_, dev_mem, hin⟩).2.2 (sa_byte hB hS (by omega)).2
  generalize hE : Env.ofMachine st.data [(sa st.data 64, 72), (la hrkDevice, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 26)).toBitVec = E
  have hwf : E.WFRo := by
    subst hE
    refine wfRo_split [(sa st.data 64, 72), (la hrkDevice, 8)] [] rfl rfl (fun r hr ↦ ?_)
      (.cons (fun q hq ↦ ?_) (.cons (fun q hq ↦ nomatch hq) .nil)) fun _ _ _ hr ↦ nomatch hr
    · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨fun i hi ↦ stackOk_mapped hB.rt.1 (sa_byte hB hS (by simp only at hi; omega)).2, hfn⟩
      · exact ⟨hdm, hdn⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact hap
  have hm0 : Match E entryS st.data := by
    subst hE
    have hi : Match (Env.ofMachine st.data [(sa st.data 64, 72), (la hrkDevice, 8)] (fun _ ↦ 0)
        (Host.addrOf (k + 26)).toBitVec) (init [72, 8] [(.rsp, .ptr 0 64)] [(hrkDevice, 1)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨by
        show rspOf st.data = sa st.data 64 + BitVec.ofNat 64 64
        rw [sa_add (Nat.le_refl _)]
        exact (BitVec.sub_zero _).symm, trivial⟩ ⟨rfl, trivial⟩ (bounds := []) trivial (aliases := []) trivial
    refine hi.withKnownBytes ?_
    have : WordAt st.data.dmem (la hrkDevice + BitVec.ofNat 64 0) 4 (3#64 : BitVec 64).toNat := by
      rw [show la hrkDevice + BitVec.ofNat 64 0 = la hrkDevice from BitVec.add_zero _]
      exact hdev
    exact this.bytes
  refine walk_run hp wEntry hwf (rets_ok (j := 26) rfl (by rw [← hE]; rfl)) hpc hm0 [(0, 0, 64)] (fun lf hlf ↦ ?_)
    fun lf hlf st1 h hk hs ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · rfl
  have hmem : E.mem0 = st.data.dmem := by rw [← hE]; rfl
  have hreg0 : E.regions[0]? = some (sa st.data 64, 72) := by rw [← hE]; rfl
  have hbase : E.base 0 = sa st.data 64 := by rw [← hE]; rfl
  rw [hmem] at hk hs
  have ptr : ∀ n : Nat, n ≤ 64 → E.base 0 + BitVec.ofNat 64 n = sa st.data (64 - n) := fun n hn ↦ by
    rw [hbase, sa_add hn]
  have hs' : SameOutside st.data.dmem st1.data.dmem (scratch st.data S) := fun p hp ↦
    hs p fun ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ hp (by
      rw [List.mem_singleton] at hq
      subst hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg0.symm.trans hb))
      rw [sa_nat hB hS] at h4 h5
      rw [scratch_iff h1]
      simp only at h4 h5
      omega)
  have hrun : Run rt σ σ (scratch st.data S) st.data st1.data := hB.run_of hk hs' (fun p hp ↦ .inl (hB.scr hp))
    (hB.os_same hs' fun p hp ↦ hB.os_scr (hB.scr hp))
  have wr : ∀ (o : Nat) (v : Sym) (x : BitVec 64), o + 8 ≤ 72 → o ≤ 64 →
      (∀ i < 8, findWrite 0 (o + i) wEntry.S0.mem = some (v, i)) → v.eval E = x →
      WordAt st1.data.dmem (sa st.data (64 - o)) 8 x.toNat := fun o v x ho ho' hw hv ↦ by
    have := word_written h.1 (r := 0) (o := o) (n := 8) hreg0 ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rwa [hv, sa_add ho'] at this
  have hz : sa st.data 0 = rspOf st.data := BitVec.sub_zero _
  refine cont st1 h.2.2.1 h.2.2.2 ⟨hrun, (h.1.regs .rsp _ rfl).trans (ptr 0 (by decide)),
    (h.1.regs .rbp _ rfl).trans (ptr 56 (by decide)), h.1.regs .rdi _ rfl,
    (h.1.regs .rsi _ rfl).trans (ptr 32 (by decide)), h.1.regs .rdx _ rfl,
    h.1.df.trans (by rw [← hE]; exact hB.df),
    wr 16 (.bin .add .W64 (.label hrkDevice) (.lit 4)) _ (by decide) (by decide) (by decide +kernel) add64,
    wr 24 (.ptr 0 40) _ (by decide) (by decide) (by decide +kernel) (ptr 40 (by decide)),
    wr 32 (.ptr 0 16) _ (by decide) (by decide) (by decide +kernel) (ptr 16 (by decide)),
    wr 40 (.bin .and .W64 (.load 0 40 8) (.lit 0)) 0#64 (by decide) (by decide) (by decide +kernel) ?_,
    wr 48 (.reg .rbx) _ (by decide) (by decide) (by decide +kernel) (by rw [← hE]; rfl),
    wr 56 (.reg .rbp) _ (by decide) (by decide) (by decide +kernel) (by rw [← hE]; rfl), ?_, ?_, fun r hr ↦ ?_⟩
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact BitVec.and_zero
  · rw [hz]
    refine (wordAt_ret fun i hi ↦ ?_).of_off hs' fun i hi hx ↦ ?_
    · have := (sa_byte hB (n := 0) (i := i) (by omega) (by omega)).2
      rw [hz] at this
      exact stackOk_mapped hB.rt.1 this
    · have := (sa_byte hB (n := 0) (i := i) (by omega) (by omega)).1
      rw [hz] at this
      rw [scratch_iff h1, this] at hx
      omega
  · refine hdev.of_off hs' fun i hi hx ↦ ?_
    exact (hds i (by simp only; omega)).1 (hB.scr hx)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (h.1.regs .r12 _ rfl).trans (by rw [← hE]; rfl)
    · exact (h.1.regs .r13 _ rfl).trans (by rw [← hE]; rfl)
    · exact (h.1.regs .r14 _ rfl).trans (by rw [← hE]; rfl)
    · exact (h.1.regs .r15 _ rfl).trans (by rw [← hE]; rfl)

/-- **`OnceLock<File>::initialize`** for `getrandom::DEVICE`, from the word `3`. -/
theorem init_ok (hS : 720 + S0 ≤ S) (hp : NativeRustcX64.Placed code k) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) {W : Seen} {A : Label → Int64 → Prop} (hA : A "open64" (Host.addrOf (ko + 95)))
    (hW : HrkCallsWith rt Cm U S0 e W) (hO : OnceCallContSpec rt (544 + S0)) {Z : BitVec 64 → Prop} {E D : Nat → Seen → MachineState → Prop} (hX : Keeps rt Cm U I W A e Z E D) {F : Seen} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 0))
    (hB : Base rt S σ st.data) (hdev : WordAt st.data.dmem (la hrkDevice) 4 3) (hx : Z (rspOf st.data - 640#64 - 80#64))
    {q : Nat} (K : ∀ q F', Seen.Le F F' → ∀ r, r.pc = retOf st.data ∧ rspOf r.data = rspOf st.data + 8#64 ∧ Post F' e rt S σ st.data r.data → Eventually (step1 Host.exe) (E q F') r) :
    Eventually (step1 Host.exe) (E q F) st := by
  have hof : onceFrame = 112 := rfl
  have h1 := hB.rt.1.1
  have h2 := hB.rt.1.2.1
  refine to_once (by omega) hp hpc hB hdev fun st1 hpc1 hret1 h ↦ ?_
  -- What follows the return of `Once::call`, with the calls `F'` that the closure made.
  have after : ∀ q F', Seen.Le F F' → ∀ st2 : MachineState, st2.pc = retOf st1.data → rspOf st2.data = rspOf st1.data + 8#64 →
      OnceStatePost rt (544 + S0) σ (fun _ m1 m2 ↦ Dev.Post F' e rt S σ st.data m1 m2) st1.data st2.data → Eventually (step1 Host.exe) (E q F') st2 := ?_
  · have hs : st1 = ⟨st1.data, Kraken.label! onceCallLabel⟩ := by rw [← hpc1]
    rw [hs]
    refine hO _ σ (Kraken.label! hrkDeviceClosure) st1.data (once_pre hB (by omega) h) (fun st2 h1 h2 h3 ↦ after q F .refl st2 h1 h2 ?_) fun m1 hc back ↦ ?_
    · exact ⟨h3.1, h3.2.1, fun h ↦ let ⟨_, _, _, _, _, h, _⟩ := h3.2.2.1 h; h.elim, h3.2.2.2⟩
    · have hpre := (to_closure hB (by omega) h hc).1
      refine Dev.dev_ok (st := ⟨m1, _⟩) (by omega) hpd hpo hpi hA hW hX rfl hpre hx fun q F' hle u ⟨h1, h2, h3⟩ ↦ back u h1 h2 (closure_ret hB (by omega) h hc h3) _ fun st2 h4 h5 h6 ↦ after q F' hle st2 h4 h5 ?_
      refine ⟨h6.1, h6.2.1, fun h ↦ ?_, h6.2.2.2⟩
      obtain ⟨a, b, w, h7, h8, ⟨rfl, rfl⟩, h9⟩ := h6.2.2.1 h
      exact ⟨_, _, w, h7, h8, h3, h9⟩
  intro q F' hle st2 hpc2 hrsp2 hpost
  refine Eventually.bind (p := Goal (fun _ ↦ False) F' e rt S σ st.data) ?_ fun st' h ↦ h.elim (K q F' hle st') False.elim
  obtain ⟨⟨σ', hr⟩, hbx, hbp, hra, v, hv, hdv⟩ := after_once hB (by omega) (by omega) h hpost
  have hsv := hpost.1
  -- The return.
  have hfn : NoWrap (sa st.data 64) 72 := by
    unfold NoWrap
    rw [sa_nat hB (by omega)]
    omega
  generalize hE : Env.ofMachine st2.data [(sa st.data 64, 72)] (fun _ ↦ 0) 0 = E
  have hwf : E.WFRo := by
    subst hE
    refine wfRo_split [(sa st.data 64, 72)] [] rfl rfl (fun r hm ↦ ?_) (List.pairwise_singleton _ _)
      fun _ _ _ hr ↦ nomatch hr
    rw [List.append_nil, List.mem_singleton] at hm
    subst hm
    exact ⟨fun i hi ↦ hr.kept _ (stackOk_mapped hB.rt.1 (sa_byte hB (by omega) (by simp only at hi; omega)).2)
      (hB.rt.2.2.2.1 _ (sa_byte hB (by omega) (by simp only at hi; omega)).2), hfn⟩
  have hbase : E.base 0 = sa st.data 64 := by rw [← hE]; rfl
  have hrsp1 : rspOf st1.data = sa st.data 64 := h.rsp
  have hm0 : Match E backS st2.data := by
    subst hE
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, ?_, trivial⟩ (labels := []) trivial (bounds := []) trivial
      (aliases := []) trivial
    · exact hrsp2.trans (by rw [hrsp1]; rfl)
    · exact ((hsv.1 .rbp rfl).trans h.rbp).trans (sa_add (n := 64) (j := 56) (by decide)).symm
  refine walk_run hp wBack hwf (fun lf hlf ↦ ?_) (hpc2.trans hret1) hm0 [] (fun lf hlf ↦ ?_)
    fun lf hlf st3 h3 _ _ ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · exact trivial
  · rfl
  have hd3 : st3.data.dmem = st2.data.dmem := (h3.1.dmem_eq_ro hwf rfl).trans (by rw [← hE]; rfl)
  have ld : ∀ (o : Nat) (x : BitVec 64), o ≤ 64 → WordAt st2.data.dmem (sa st.data (64 - o)) 8 x.toNat →
      (Sym.load 0 o 8).eval E = x := fun o x ho hw ↦ by
    have hw' : WordAt E.mem0 (sa st.data (64 - o)) 8 x.toNat := by
      rw [← hE]
      exact hw
    exact load_reg (by rw [hbase, sa_add ho]) hw'
  have kp : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg st3.data r = reg st.data r := fun r hm ↦ by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> rfl
    have h4 : reg st3.data r = reg st2.data r := by
      have he : ∀ r, E.regs r = reg st2.data r := fun r ↦ by rw [← hE]; rfl
      rw [← he]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact h3.1.regs .r12 _ rfl
      · exact h3.1.regs .r13 _ rfl
      · exact h3.1.regs .r14 _ rfl
      · exact h3.1.regs .r15 _ rfl
    exact h4.trans ((hsv.1 r hc).trans (h.keep r hm))
  refine .done _ (.inl ⟨?_, ?_, ⟨σ', hr.congr hd3⟩, fun r hm ↦ ?_,
    h3.1.df.trans (by rw [← hE]; exact hpost.2.1), ?_⟩)
  · have hpc3 : st3.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval E) := h3.2.2
    rw [hpc3, ld 64 _ (by decide) hra]
    exact Int64.ofBitVec_toBitVec _
  · refine (h3.1.regs .rsp _ rfl).trans ?_
    show E.base 0 + BitVec.ofNat 64 72 = _
    rw [hbase]
    show rspOf st.data - 64#64 + 72#64 = _
    bv_omega
  · rcases List.mem_cons.mp (calleeSaved_mem hm) with rfl | hm
    · exact (h3.1.regs .rbx _ rfl).trans (ld 48 _ (by decide) hbx)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (h3.1.regs .rbp _ rfl).trans (ld 56 _ (by decide) hbp)
    · exact kp r hm
  · rw [hd3, show reg st3.data .rax = v from (h3.1.regs .rax _ rfl).trans (ld 40 v (by decide) hv)]
    exact hdv

end

end

end ProverAsm.Runtime.Hrk.Init
