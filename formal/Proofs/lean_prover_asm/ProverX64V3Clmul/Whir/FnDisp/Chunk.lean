module

public import ProverX64V3Clmul.Whir.FnDisp.Entry
public import ProverX64V3Clmul.Whir.Chunks.Contract
import ProverAsm.Heavy

/-!
# A function of WHIR that fills a new buffer chunk by chunk (x86-64)

- `Before.pt`: a point with no dispatch before it is one where a site's dispatch can start, whatever the job.
- `JobIn`: the point before the tasks, for a job `J` of the chunks' family (`ChunkJob`) whose buffer is a new block of the function. `Done`: the point after them: each element is made.
- `JobIn.pooled`: **the tasks on the pool**, by a dispatch inlined in the function (`SiteC`).
- `ChunkJob.Alone`, `JobIn.alone`: **the tasks by the function itself**, which calls the job's trampoline on all of them. No runtime is called there.
-/

namespace ProverX64V3Clmul.Whir.FnDisp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.Chunks (ChunkJob)

@[expose] public section

/-- The number of the job's tasks. -/
def tasks (J : ChunkJob) : Nat := (J.n + J.w - 1) / J.w

/-- **Where the function's frame is**: `N` bytes from `F`, `d` bytes below the entry's RSP, and `S1` bytes for what it calls. -/
structure Geo (c : Fn) (F : BitVec 64) (N d S1 : Nat) : Prop where
  at_ : F.toNat + d = (rspOf c.m).toNat
  top : N ≤ d + 8
  low : S1 + d ≤ c.S

/-- **Before the tasks of `J`**, at the state `s`: the buffer is a new block; a byte that the claims read is in the frame, and none of `Fw`, or in an argument's region. -/
structure JobIn [Kraken.Labels] (c : Fn) (J : ChunkJob) (F : BitVec 64) (N : Nat) (Fw : BitVec 64 → Prop) (σ1 : RtState) (s : MachineData) (X : BitVec 64 → Prop) : Prop where
  before : Before c σ1 s X
  wr : ∀ q, X q → InRegions c.rw q ∧ (c.m.dmem.get? q).isSome
  ok : J.Ok
  inv : J.ChunkInv s.dmem
  pos : 0 < J.n
  live : (J.base, J.sz * J.n) ∈ σ1.live
  new : (J.base, J.sz * J.n) ∉ c.σ.live
  reads : ∀ q, J.Reads q → (F.toNat ≤ q.toNat ∧ q.toNat < F.toNat + N ∧ ¬ Fw q) ∨ ∃ r ∈ c.rw ++ c.ro, InRange r.1 r.2 q ∧ (c.m.dmem.get? q).isSome
  fw : ∀ q, Fw q → scratch c.m c.S q

/-- **After the tasks**, at `e`, from `s`. -/
structure Done [Kraken.Labels] (c : Fn) (J : ChunkJob) (F : BitVec 64) (Fw : BitVec 64 → Prop) (s : MachineData) (X : BitVec 64 → Prop) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat)
    (e : MachineData) : Prop where
  since : Since c σ2 l2 e X
  out : ∀ j < J.n, ∀ i < J.sz, e.dmem.get? (J.base + BitVec.ofNat 64 (J.sz * j + i)) = some (J.new s.dmem j i)
  live : (J.base, J.sz * J.n) ∈ σ2.live
  line : ∀ i < c.T, (J.base, J.sz * J.n) ≠ lineBlock (l2 i)
  keep : ∀ q, ¬ c.Disp q → ¬ scratchRet c.m c.S q ∨ F.toNat ≤ q.toNat → ¬ Fw q → e.dmem.get? q = s.dmem.get? q

/-- **The contract of a job's trampoline called alone**, with `S1` bytes of stack: all tasks as one claim, on the function's own thread. -/
def _root_.ProverX64V3Clmul.Whir.Chunks.ChunkJob.Alone [Host] (J : ChunkJob) (S1 : Nat) (entry : Int64) : Prop :=
  ∀ m, reg m .rdi = J.data → (reg m .rsi).toNat = 0 → (reg m .rdx).toNat = tasks J → StackOk m S1 → CallRule m → (∀ p, scratchRet m S1 p → ¬ J.Bytes p) → J.ChunkInv m.dmem →
    Eventually (step1 Host.exe) (RetOf (fun m m' ↦ SameOutside (J.eff ⟨0, tasks J, 0⟩ m.dmem) m'.dmem (scratch m S1) ∧ Saved m m' ∧ m'.df = false) m) ⟨m, entry⟩

end

public section

/-! ## The claims' values -/

section
variable {J : ChunkJob} {d d' : DataMem} {q : BitVec 64}

theorem lo_zero (J : ChunkJob) : J.lo 0 = 0 := by simp [ChunkJob.lo]

theorem lo_tasks (h : 0 < J.w) : J.lo (tasks J) = J.n := by
  refine Nat.min_eq_left ?_
  have := Nat.div_add_mod (J.n + J.w - 1) J.w
  have := Nat.mod_lt (J.n + J.w - 1) h
  unfold tasks
  omega

theorem tasks_pos (h : 0 < J.w) (hn : 0 < J.n) : 0 < tasks J := Nat.div_pos (by omega) h

/-- New elements from memories that agree on what the claims read and on the element. -/
theorem new_agree (ok : J.Ok) (h : ∀ q, J.Bytes q → d'.get? q = d.get? q) (hf : J.base.toNat + J.sz * J.n < 2 ^ 64) {j i : Nat} (hj : j < J.n) (hi : i < J.sz) :
    J.new d' j i = J.new d j i := by
  refine ok.new d' d j hj (fun p hp ↦ h p (.inl (.inr hp))) (fun i' hi' ↦ h _ (.inr ?_)) i hi
  have h1 : J.sz * j + J.sz ≤ J.sz * J.n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  show (_ - J.base).toNat < _
  rw [toNat_add_ofNat_sub J.base (by omega)]
  omega

/-- **Claims in order make each element once**, from the memory at the start. -/
theorem run_get (ok : J.Ok) {T b : Nat} : ∀ (cs : List Claim) (a : Nat) (d : DataMem), J.ChunkInv d → Tiles T a b cs → ∀ q, (runClaims J.eff cs d).get? q =
    if J.sz * J.lo a ≤ (q - J.base).toNat ∧ (q - J.base).toNat < J.sz * J.lo b then some (J.new d ((q - J.base).toNat / J.sz) ((q - J.base).toNat % J.sz)) else d.get? q
  | [], a, d, _, h, q => by
    have := Nat.mul_le_mul_left J.sz (J.lo_mono (show b ≤ a from h))
    exact (ite_eq_right (by omega)).symm
  | k :: ks, a, d, hi, ⟨h1, h2, h3, _, h5⟩, q => by
    have hf := hi.fits
    have hs := ok.size
    have m1 := Nat.mul_le_mul_left J.sz (J.lo_mono (show a ≤ k.stop by omega))
    have m2 := Nat.mul_le_mul_left J.sz (J.lo_mono h3)
    have m3 := Nat.mul_le_mul_left J.sz (J.lo_le b)
    have hg := J.get?_eff hf k d
    have hi' : J.ChunkInv (J.eff k d) := hi.of_agree ok (fun q hq ↦ by
        rw [hg q]; exact ite_eq_right fun hw ↦ hi.apart q hw.out hq) fun q hq ↦ by
      rw [hg q]; split
      · rfl
      · obtain ⟨i, hi', rfl⟩ := off_of_inRange hq; exact hi.mapped i hi'
    rw [runClaims, run_get ok ks k.stop _ hi' h5 q]
    by_cases h : J.sz * J.lo k.stop ≤ (q - J.base).toNat ∧ (q - J.base).toNat < J.sz * J.lo b
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, h.2⟩]
      have hj : (q - J.base).toNat / J.sz < J.n := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.mul_comm]; omega)
      have hl : J.lo k.stop ≤ (q - J.base).toNat / J.sz := (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; exact h.1)
      refine congrArg some (ok.new _ d _ hj (fun p hp ↦ ?_) (fun i hi'' ↦ ?_) _ (Nat.mod_lt _ hs))
      · rw [hg p]; exact ite_eq_right fun hw ↦ hi.apart p hw.out (.inr hp)
      · rw [hg]
        refine ite_eq_right fun hw ↦ ?_
        have n1 := Nat.mul_le_mul_left J.sz hl
        have n2 : J.sz * ((q - J.base).toNat / J.sz) + J.sz ≤ J.sz * J.n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
        have hw2 := hw.2
        rw [toNat_add_ofNat_sub J.base (by omega)] at hw2
        omega
    · rw [ite_eq_right h, hg q]
      have hW : J.W k q ↔ J.sz * J.lo a ≤ (q - J.base).toNat ∧ (q - J.base).toNat < J.sz * J.lo k.stop := by rw [← h1]; rfl
      by_cases hw : J.W k q
      · rw [ite_eq_left hw, ite_eq_left]
        have := hW.1 hw; omega
      · rw [ite_eq_right hw, ite_eq_right]
        have := mt hW.2 hw; omega

/-- **All claims**: the buffer is made, the other bytes are as they were. -/
theorem run_all (ok : J.Ok) (hi : J.ChunkInv d) {T : Nat} {cs : List Claim} (ht : Tiles T 0 (tasks J) cs) (q : BitVec 64) :
    (J.Out q → (runClaims J.eff cs d).get? q = some (J.new d ((q - J.base).toNat / J.sz) ((q - J.base).toNat % J.sz))) ∧ (¬ J.Out q → (runClaims J.eff cs d).get? q = d.get? q) := by
  rw [run_get ok cs 0 d hi ht q, lo_zero, lo_tasks hi.width]
  exact ⟨fun h ↦ ite_eq_left ⟨by omega, h⟩, fun h ↦ ite_eq_right fun h' ↦ h h'.2⟩

/-- Byte `i` of element `j`, as a byte of the buffer. -/
theorem elt (ok : J.Ok) (hf : J.base.toNat + J.sz * J.n < 2 ^ 64) {j i : Nat} (hj : j < J.n) (hi : i < J.sz) :
    J.Out (J.base + BitVec.ofNat 64 (J.sz * j + i)) ∧ (J.base + BitVec.ofNat 64 (J.sz * j + i) - J.base).toNat / J.sz = j ∧
      (J.base + BitVec.ofNat 64 (J.sz * j + i) - J.base).toNat % J.sz = i := by
  have h1 : J.sz * j + J.sz ≤ J.sz * J.n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have e := toNat_add_ofNat_sub J.base (x := J.sz * j + i) (by omega)
  refine ⟨by show (_ - J.base).toNat < _; rw [e]; omega, ?_, ?_⟩ <;> rw [e]
  · rw [Nat.mul_add_div ok.size, Nat.div_eq_of_lt hi, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

end

/-! ## The bytes of the job -/

section
variable [Kraken.Labels] {c : Fn} {J : ChunkJob} {F : BitVec 64} {N d S1 : Nat} {Fw : BitVec 64 → Prop} {σ1 : RtState} {s : MachineData} {X : BitVec 64 → Prop} {q : BitVec 64}

theorem JobIn.size (h : JobIn c J F N Fw σ1 s X) : 0 < J.sz * J.n := Nat.mul_pos h.ok.size h.pos

/-- The buffer is no worker's line. -/
theorem JobIn.line (h : JobIn c J F N Fw σ1 s X) (hc : c.Ok) : ∀ i < c.T, (J.base, J.sz * J.n) ≠ lineBlock (c.sc.lines i) := fun i hi e ↦ by
  refine h.new (e ▸ (hc.ready.1.2.2.2.1 i hi).2.1 (Nat.pos_of_ne_zero fun h0 ↦ ?_))
  have h1 := h.size
  have h2 : J.sz * J.n = (lineBlock (c.sc.lines i)).2 := congrArg Prod.snd e
  have h3 : (lineBlock (c.sc.lines i)).2 = 0 := by unfold lineBlock lineBytes; simp [h0]
  omega

theorem JobIn.out_rt (h : JobIn c J F N Fw σ1 s X) (hq : J.Out q) : c.Rt q := h.before.since.new h.live h.new hq

/-- **A byte of the job.** -/
theorem JobIn.byte (h : JobIn c J F N Fw σ1 s X) (hc : c.Ok) (g : Geo c F N d S1) (hq : J.Bytes q) :
    (¬ scratchRet c.m c.S q ∨ F.toNat ≤ q.toNat) ∧ ¬ c.Used q ∧ OffRt σ1 c.T c.sc.tbs c.sc.off c.sc.lines q ∧ (s.dmem.get? q).isSome ∧ ¬ Fw q := by
  have P := h.before.since
  have g1 := g.at_; have g2 := g.top; have g3 := g.low
  rcases hq with hq | hq
  · rcases h.reads q hq with ⟨a1, a2, a3⟩ | ⟨r, hr, hx, hm⟩
    · have hs : scratchRet c.m c.S q := hc.stk.2 (by omega)
      have hd := hc.stk_disp hs
      obtain ⟨j, hj, e⟩ := off_of_inRange hs
      exact ⟨.inr a1, fun hu ↦ (hc.used hu).1 hs, P.off hd (hc.stk_got hs), P.mapped hd (by rw [e]; exact hc.rt.1.2.2 j hj), a3⟩
    · obtain ⟨b1, -, b3, -, b5⟩ := hc.reg hr hx
      have hd := hc.reg_disp hr hx hm
      exact ⟨.inl b1, b5, P.off hd b3, P.mapped hd hm, fun hf ↦ b1 (LibcWitness.scratch_scratchRet (h.fw q hf))⟩
  · have hr := h.out_rt hq
    have hs : ¬ scratchRet c.m c.S q := fun hs ↦ hc.stk_disp hs (rt_disp hr)
    obtain ⟨b1, b2⟩ := P.block h.live (h.line hc) hq
    exact ⟨.inl hs, hc.rt_used hr, b1, b2, fun hf ↦ hs (LibcWitness.scratch_scratchRet (h.fw q hf))⟩

/-- No byte of the job is the dispatcher's number. -/
theorem JobIn.cell (h : JobIn c J F N Fw σ1 s X) (hc : c.Ok) (g : Geo c F N d S1) (hq : J.Bytes q) : ¬ InRange c.cell 8 q :=
  fun hx ↦ (h.byte hc g hq).2.1 (.inl (.inr (.inr (.inr (.inl hx)))))

end

/-! ## On the pool -/

section
variable [Host] {c : Fn} {J : ChunkJob} {C : SiteC} {F : BitVec 64} {d Sd : Nat} {σ1 : RtState} {s : MachineData} {X : BitVec 64 → Prop} {entry : Int64}

/-- **The entry, as the pool's lemmas take it.** -/
theorem entryOk (hc : c.Ok) (hv : VtableSlotAt c.m.dmem (addrOf C.vt) vtableCall entry) (hr : (addrOf C.vt, vtableCall + 8) ∈ c.ro) :
    EntryOk c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc [] (addrOf C.vt) c.m := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hc.shared
  have nil : ∀ {q}, InRegions (c.sc.regions c.T ++ []) q → InRegions (c.sc.regions c.T) q := fun ⟨r, hr, hx⟩ ↦ ⟨r, by rwa [List.append_nil] at hr, hx⟩
  refine ⟨hc.rt, hc.ready, ⟨a1, a2, a3, fun q hq ↦ ?_, fun hT q hq ↦ ?_, a6⟩, hc.stack, fun q ⟨_, hr, _⟩ ↦ (nomatch hr), fun _ _ _ ⟨_, hr, _⟩ ↦ (nomatch hr), fun q hq ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := a4 q hq
    exact ⟨h1, h2, h3, fun hx ↦ by
      obtain ⟨r, hr, hx⟩ := nil hx
      exact h4 ⟨r, List.mem_append_left _ hr, hx⟩⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := a5 hT q hq
    exact ⟨h1, h2, h3, h4, fun _ hr ↦ (nomatch hr)⟩
  · obtain ⟨h1, h2, -, h4, -⟩ := hc.reg (List.mem_append_right _ hr) (q := q) (BarFix.sub (N := vtableCall + 8) hq (Nat.le_refl _) (by decide))
    exact ⟨LocalJob.mapped_at hv.1.1 hq, h2, h1, fun hx ↦ h4 (nil hx)⟩

/-- **A state before the tasks is one before a dispatch.** -/
theorem Before.pt (h : Before c σ1 s X) (hc : c.Ok) (hX : ∀ q, X q → InRegions c.rw q) (g : Geo c F C.N d (Sd + drainFrame + 8)) (hT : 2 ≤ c.T) (hal : F.toNat % 16 = 0)
    (hv : VtableSlotAt c.m.dmem (addrOf C.vt) vtableCall entry) (hr : (addrOf C.vt, vtableCall + 8) ∈ c.ro) (hkn : ∀ x ∈ C.kn, reg s x.1 = BitVec.ofNat 64 x.2) :
    Pt C c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.m F Sd c.sc.lines σ1 s := by
  have g1 := g.at_; have g2 := g.top; have g3 := g.low
  obtain ⟨k1, k2, -⟩ := hc.rt.1
  have P := h.since
  have hP := hc.ready
  have hP' := P.rt.2.2.1
  have W := (hP'.1.2.1 hT).words
  have hanw := (hP.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
  have same : ∀ {q}, c.Used q → s.dmem.get? q = c.m.dmem.get? q := h.used hc hX
  have mem : ∀ {q}, PoolMem c.pool c.wp c.T c.m.dmem q → c.Used q := fun hq ↦ .inl (.inl hq)
  have vt : ∀ {q}, InRange (addrOf C.vt + BitVec.ofNat 64 vtableCall) 8 q → InRange (addrOf C.vt) (vtableCall + 8) q := fun hq ↦ BarFix.sub hq (Nat.le_refl _) (by decide)
  have arr : ∀ q, InRange (c.pool + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange c.wp (workerBytes * c.T) q → s.dmem.get? q = c.m.dmem.get? q :=
    fun q hq ↦ same (mem ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (by decide) (by decide))) fun hq ↦ .inr (.inl hq)⟩)
  refine ⟨hT, ⟨_, entryOk hc hv hr⟩, by omega, by omega, hal, fun q h1 h2 ↦ hc.stk.2 (by omega), .of_agree (fun q hn hm ↦ P.kept q (fun hx ↦ hn (.inl hx)) hm) (fun q ho ↦ .inl (P.rtMem (.inl ho)))
    (fun i hi q hx ↦ .inl (.inr (.inr ⟨i, hi, hx⟩))) P.rt.2.2.2.2.2.2.2 hanw arr (fun q ⟨i, h0, hi, hx⟩ ↦ same (.inr (.inl ⟨i, hi, .inr (by rwa [← (hP.1.2.2.2.1 i hi).2.2.2.2.1])⟩))),
    fun b hb hn _ ↦ ?_, P.rt.1, hP'.1.2.2.2.1, ⟨W.1, W.2.1, W.2.2.1, W.2.2.2.2.2, W.2.2.2.1, W.2.2.2.2.1⟩, fun q hq ↦ ?_, fun q hq ↦ (hc.reg (List.mem_append_right _ hr) (vt hq)).2.2.2.2,
    hc.gpc, hkn⟩
  · refine P.rt.2.1 b hb (fun hx ↦ ?_) (fun hx ↦ (nomatch hx))
    obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
    exact hn i (List.mem_range.mp hi) e.symm
  · rcases hq with hq | hq | hq | hq
    · exact same (P.pool (.inr (.inl hq)))
    · obtain ⟨b1, b2, b3, -, b5, -⟩ := hc.threadRo hT hq
      exact h.quiet q (by rintro (hx | hx | hx | hx); exacts [b1 hx, b2 hx, not_none_of_some b3 hx, b5 (hX q hx)])
    · exact h.region hc (List.mem_append_right _ hr) (vt hq) (LocalJob.mapped_at hv.1.1 hq) fun hx ↦ by
        obtain ⟨r, hr', hx⟩ := (hX q hx)
        exact hc.rw_ro hr' hr hx (vt hq)
    · exact same (P.pool (.inr (.inr (.inl hq))))

/-- **The tasks are a job of the site.** -/
theorem JobIn.jobAt (h : JobIn c J F C.N (FrW C F) σ1 s X) (hc : c.Ok) (g : Geo c F C.N d (Sd + drainFrame + 8)) (hT : 2 ≤ c.T)
    (hv : VtableSlotAt c.m.dmem (addrOf C.vt) vtableCall entry) (hr : (addrOf C.vt, vtableCall + 8) ∈ c.ro) (hdata : J.data = F + BitVec.ofNat 64 C.env)
    (htk : tasks J = (C.tkVal s F).toNat) (hsm : tasks J < 2 ^ 62) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off)
    (hrun : J.ChunksRun c.rt Sd c.T (addrOf C.vt) c.cell entry fun _ ↦ False) :
    JobAt C c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.m F Sd c.sc.lines σ1 (J.job (addrOf C.vt) entry) J.Bytes (fun _ ↦ J.Reads) J.W J.eff J.Out (fun _ ↦ False) s := by
  have hi := h.inv
  have invm : ∀ {m : DataMem}, (∀ q, J.Bytes q → m.get? q = s.dmem.get? q) → J.ChunkInv m := fun hm ↦ hi.of_agree h.ok (fun q hq ↦ hm q (.inl hq)) fun q hq ↦ by
    rw [hm q (.inr hq)]; exact (h.byte hc g (.inr hq)).2.2.2.1
  have vt : ∀ {q}, InRange (addrOf C.vt + BitVec.ofNat 64 vtableCall) 8 q → InRange (addrOf C.vt) (vtableCall + 8) q := fun hq ↦ BarFix.sub hq (Nat.le_refl _) (by decide)
  refine
    { data := hdata
      vtable := rfl
      entry := hv
      tasks := htk
      small := hsm
      byte := fun q hq ↦ ?_
      reads := fun _ q _ hq ↦ .inl (.inl hq)
      writes := fun cl q _ hq ↦ ⟨.inr hq.out, hq.out⟩
      wr := fun q hq ↦ ?_
      run := fun {o m slot out J₀ I} hA hm _ hJ ↦ ?_
      loc := fun {m m' σ' l'} D hm q h1 h2 ↦ ?_ }
  · obtain ⟨b1, b2, b3, b4, b5⟩ := h.byte hc g hq
    refine ⟨b4, b2, b3, fun hx ↦ b1.elim (fun h ↦ h (hc.stk.2 ?_)) fun h ↦ by omega, b5⟩
    have := g.at_; have := g.low
    omega
  · have hx := h.out_rt hq
    refine ⟨fun hs ↦ hc.stk_disp hs (rt_disp hx), hc.rt_used hx, fun hy ↦ ?_⟩
    rcases hy with hy | hy | hy | hy
    · exact hc.rt_used hx (h.before.since.pool (.inr (.inl hy)))
    · obtain ⟨-, r2, r3, r4, -⟩ := hc.threadRo hT hy
      rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact r2 hx
      · exact not_none_of_some r3 hx
      · exact r4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
    · exact hc.reg_disp (List.mem_append_right _ hr) (vt hy) (LocalJob.mapped_at hv.1.1 hy) (rt_disp hx)
    · exact hc.rt_used hx (h.before.since.pool (.inr (.inr (.inl hy))))
  · exact ClaimRunIn.dispatch hd hA hrun (J.confined h.ok hi.fits fun i hi' hb ↦ h.cell hc g hb (inRange_ofNat hi' (by decide)))
      (fun cl cl' _ _ ha q hw ↦ ChunkJob.apart (invm hm) ha hw) hJ fun cl d _ hag hmj ↦
        hi.of_agree h.ok (fun q hq ↦ (hag q (.inl hq)).trans (hm q (.inl hq))) fun q hq ↦ hmj q (.inr hq)
  · obtain ⟨cs, ht, hs⟩ := D.run
    rw [hs q fun hx ↦ h1 (hx.imp_right (Or.imp_right (Or.imp_right And.left)))]
    exact (run_all h.ok (invm hm) ht q).2 h2

/-- **The tasks on the pool**, from the test of `POOL` to the end of the dispatch. -/
theorem JobIn.pooled {k : Nat} (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) {st : MachineState} (h : JobIn c J F C.N (FrW C F) σ1 st.data X) (hc : c.Ok)
    (g : Geo c F C.N d (Sd + drainFrame + 8)) (hT : 2 ≤ c.T) (hal : F.toNat % 16 = 0) (hv : VtableSlotAt c.m.dmem (addrOf C.vt) vtableCall entry)
    (hr : (addrOf C.vt, vtableCall + 8) ∈ c.ro) (hkn : ∀ x ∈ C.kn, reg st.data x.1 = BitVec.ofNat 64 x.2) (hdata : J.data = F + BitVec.ofNat 64 C.env)
    (htk : tasks J = (C.tkVal st.data F).toNat) (hsm : tasks J < 2 ^ 62) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hbud : c.rt.budget ≤ Sd + drainFrame)
    (hrun : J.ChunksRun c.rt Sd c.T (addrOf C.vt) c.cell entry fun _ ↦ False) (hpc : st.pc = Host.addrOf (k + C.start)) (hrsp : rspOf st.data = F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + C.fin) ∧ rspOf st'.data = F ∧ st'.data.df = false ∧
      (∀ p ∈ C.regs, reg st'.data p.1 = p.2.val C.slots st.data F p.1) ∧ ∃ σ2 l2, Done c J F (FrW C F) st.data X σ2 l2 st'.data) st := by
  have P := h.before.since
  have hj := h.jobAt hc g hT hv hr hdata htk hsm hd hrun
  refine (site_run hC hp (h.before.pt hc (fun q hq ↦ (h.wr q hq).1) g hT hal hv hr hkn) hpc hrsp hdf hbud (stop := fun _ ↦ False) ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩ hj).mono fun st' hx ↦ ?_
  obtain ⟨σ2, l2, E⟩ := hx.resolve_left id
  have g1 := g.at_; have g3 := g.low
  have hdr : drainFrame = 128 := rfl
  obtain ⟨k1, k2, -⟩ := hc.rt.1
  have hP := P.rt.2.2.1
  have hanw := (hP.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
  have hlow : ∀ q, scratch st.data (Sd + drainFrame + 8) q ↔ F.toNat - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < F.toNat := fun q ↦ by
    have e : (F - BitVec.ofNat 64 (Sd + drainFrame + 8)).toNat = F.toNat - (Sd + drainFrame + 8) := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    unfold scratch
    rw [hrsp, Sym.inRange_iff (by rw [e]; omega), e]
    omega
  have hst : ∀ q, scratch st.data (Sd + drainFrame + 8) q → scratch c.m c.S q := fun q hq ↦ by
    have := (hlow q).1 hq
    have e : (rspOf c.m - BitVec.ofNat 64 c.S).toNat = (rspOf c.m).toNat - c.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    unfold scratch
    rw [Sym.inRange_iff (by rw [e]; omega), e]
    omega
  -- a byte that no part of the dispatch writes
  have off : ∀ q, ¬ DispatchMem (Sd + drainFrame + 8) σ1 c.pool c.wp c.T c.sc st.data q → ¬ J.Out q → ¬ FrW C F q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 h3 ↦ by
    refine E.off q (fun hx ↦ ?_) (fun hx ↦ ?_) (fun hx ↦ h1 (.inl ((hlow q).2 hx))) (fun hx ↦ ?_) h2 h3
    · exact h1 (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩)))))
    · refine h1 (.inr (.inr (.inr (.inl ?_))))
      rcases hx with hx | ⟨i, -, hi, hx⟩
      · exact .inr ⟨hT, hx⟩
      · refine .inl ⟨hT, .inr (.inl ?_)⟩
        have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
        unfold NoWrap workerBytes at hanw
        unfold InRange workerBytes at hx ⊢
        unfold workerBytes at h1
        bv_omega
    · rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact h1 (.inr (.inl hx))
      · exact h1 (.inr (.inr (.inl hx)))
      · exact h1 (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
  have hline := h.line hc
  refine ⟨E.pc, E.rsp, E.df, E.regs, σ2, l2, P.step hc (E.dispatchRt hT hP (fun i hi q hq hx ↦ ?_) fun i h0 hi j hj e ↦ ?_) E.kept hst fun q hq ↦ ?_, fun j hj i hi ↦ ?_,
    E.step.2.2.2.1 _ h.live hline, fun i hi e ↦ ?_, fun q h1 h2 h3 ↦ ?_⟩
  · exact hc.rt_used (.inr (.inr ⟨i, hi, hq⟩)) (P.pool (.inl hx))
  · have hl := ((hP.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).1
    have hpos := (P.rt.1.2.1.2.2 _ hl).2.2.2.2.1
    have hin : InRange (σ1.thr i) threadBytes (σ1.thr i) := inRange_self hpos
    have et := congrFun P.rt.2.2.2.2.2.2.2.2 i
    exact hc.rt_used (.inr (.inr ⟨j, hj, by rw [← e]; exact hin⟩)) (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl (by rw [← et]; exact hin)⟩⟩))
  · exact off q (fun hx ↦ hq (.inl hx)) (fun hx ↦ hq (.inr (.inr (.inl (h.out_rt hx))))) fun hx ↦ hq (.inr (.inr (.inr (h.fw q hx))))
  · obtain ⟨m, m', D, d1, d2, d3⟩ := E.ends
    have hf := h.inv.fits
    obtain ⟨e1, e2, e3⟩ := elt h.ok hf hj hi
    have hm : J.ChunkInv m.dmem := h.inv.of_agree h.ok (fun q hq ↦ d1 q (.inl hq)) fun q hq ↦ by rw [d1 q (.inr hq)]; exact (h.byte hc g (.inr hq)).2.2.2.1
    obtain ⟨cs, ht, hs⟩ := D.run
    rw [d3 _ (.inr e1), hs _ fun hx ↦ d2 _ (.inr e1) (hx.imp_right (Or.imp_right (Or.imp_right And.left))), (run_all h.ok hm ht _).1 e1, e2, e3, new_agree h.ok d1 hf hj hi]
  · have hb : InRange J.base (J.sz * J.n) J.base := inRange_self h.size
    obtain ⟨⟨b1, -, b3⟩, b4⟩ := P.block h.live hline hb
    rcases E.step.2.2.1 i hi J.base (by rw [← e]; exact hb) with hx | hx | ⟨i, hi, hx⟩
    · exact b1 hx
    · exact not_none_of_some b4 hx
    · exact b3 i hi (.inr hx)
  · refine off q (fun hx ↦ ?_) (fun hx ↦ h1 (rt_disp (h.out_rt hx))) h3
    rcases P.disp hx with hx | hx
    · have := (hlow q).1 hx
      exact h2.elim (fun h ↦ h (LibcWitness.scratch_scratchRet (hst q hx))) fun h ↦ by omega
    · exact h1 hx

#guard_axioms JobIn.pooled

/-! ## By the function itself -/

/-- **The tasks by the function itself**: from the call of the trampoline, whose return address is the word below `F`, to its return. -/
theorem JobIn.alone {N S1 : Nat} {Fw : BitVec 64 → Prop} (h : JobIn c J F N Fw σ1 s X) (hc : c.Ok) (g : Geo c F N d (S1 + 8)) (hal : F.toNat % 16 = 0) (hrun : J.Alone S1 entry) {e : MachineData}
    (hsp : rspOf e = F - 8#64) (hs : SameOutside s.dmem e.dmem fun q ↦ F.toNat - 8 ≤ q.toNat ∧ q.toNat < F.toNat) (hk : Kept s.dmem e.dmem) (hdf : e.df = false)
    (h1 : reg e .rdi = J.data) (h2 : (reg e .rsi).toNat = 0) (h3 : (reg e .rdx).toNat = tasks J) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf e ∧ rspOf st.data = F ∧ st.data.df = false ∧ (∀ r, calleeSaved r = true → st.data.regs.get64 r = e.regs.get64 r) ∧
      Done c J F Fw s X σ1 c.sc.lines st.data) ⟨e, entry⟩ := by
  have P := h.before.since
  have g1 := g.at_; have g3 := g.low
  obtain ⟨k1, k2, -⟩ := hc.rt.1
  have hi := h.inv
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := by rw [BitVec.toNat_sub]; simp; omega
  have e1 : (rspOf e - BitVec.ofNat 64 S1).toNat = F.toNat - 8 - S1 := by rw [hsp, BitVec.toNat_sub, hF8, BitVec.toNat_ofNat]; omega
  have hsr : ∀ q, scratchRet e S1 q ↔ F.toNat - 8 - S1 ≤ q.toNat ∧ q.toNat < F.toNat := fun q ↦ by
    unfold scratchRet; rw [Sym.inRange_iff (by rw [e1]; omega), e1]; omega
  have hlow : ∀ q, F.toNat - 8 - S1 ≤ q.toNat → q.toNat < F.toNat → scratch c.m c.S q := fun q a b ↦ by
    have e : (rspOf c.m - BitVec.ofNat 64 c.S).toNat = (rspOf c.m).toNat - c.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    unfold scratch
    rw [Sym.inRange_iff (by rw [e]; omega), e]
    omega
  have bytes : ∀ q, J.Bytes q → ¬ (F.toNat - 8 - S1 ≤ q.toNat ∧ q.toNat < F.toNat) := fun q hq hx ↦
    (h.byte hc g hq).1.elim (fun h ↦ h (LibcWitness.scratch_scratchRet (hlow q hx.1 hx.2))) fun h ↦ by omega
  have he : ∀ q, J.Bytes q → e.dmem.get? q = s.dmem.get? q := fun q hq ↦ hs q fun hx ↦ bytes q hq (by omega)
  have hie : J.ChunkInv e.dmem := hi.of_agree h.ok (fun q hq ↦ he q (.inl hq)) fun q hq ↦ by rw [he q (.inr hq)]; exact (h.byte hc g (.inr hq)).2.2.2.1
  have hstk : StackOk e S1 := ⟨by rw [hsp, hF8]; omega, by rw [hsp, hF8]; omega, fun i hi ↦ by
    have hx := (hsr _).1 (inRange_ofNat (a := rspOf e - BitVec.ofNat 64 S1) hi (by omega))
    have hx' := LibcWitness.scratch_scratchRet (hlow _ hx.1 hx.2)
    obtain ⟨j, hj, e⟩ := off_of_inRange hx'
    exact hk _ (P.mapped (hc.stk_disp hx') (by rw [e]; exact hc.rt.1.2.2 j hj))⟩
  refine (hrun e h1 h2 h3 hstk ⟨by rw [hsp, hF8]; omega, hdf⟩ (fun q hq hb ↦ bytes q hb ((hsr q).1 hq)) hie).mono fun st ⟨r1, r2, r3, r4, r5⟩ ↦ ?_
  have hf := hi.fits
  have hw := hi.width
  have hW : ∀ q, J.W ⟨0, tasks J, 0⟩ q ↔ J.Out q := fun q ↦ by
    show J.sz * J.lo 0 ≤ _ ∧ _ < J.sz * J.lo (tasks J) ↔ _
    rw [lo_zero, lo_tasks hw]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  have hsc : ∀ q, scratch e S1 q → F.toNat - 8 - S1 ≤ q.toNat ∧ q.toNat < F.toNat := fun q hq ↦ (hsr q).1 (LibcWitness.scratch_scratchRet hq)
  have off : ∀ q, ¬ (F.toNat - 8 - S1 ≤ q.toNat ∧ q.toNat < F.toNat) → ¬ J.Out q → st.data.dmem.get? q = s.dmem.get? q := fun q a b ↦ by
    rw [r3 q fun hx ↦ a (hsc q hx), J.get?_eff hf, ite_eq_right (mt (hW q).1 b)]
    exact hs q fun hx ↦ a (by omega)
  have hline := h.line hc
  refine ⟨r1, by rw [r2, hsp, BitVec.sub_add_cancel], r5, r4.1, P.quiet hc (W := fun q ↦ (F.toNat - 8 - S1 ≤ q.toNat ∧ q.toNat < F.toNat) ∨ J.Out q) (fun q hq ↦ off q (mt .inl hq) (mt .inr hq))
      (fun q hq ↦ r4.2 q (hk q hq)) h.wr (fun q hq ↦ ?_), fun j hj i hi ↦ ?_, h.live, hline, fun q a b _ ↦ ?_⟩
  · exact hq.elim (fun hq ↦ .inl (hlow q hq.1 hq.2)) fun hq ↦ .inr (.inr ⟨_, h.live, h.new, hline, hq⟩)
  · obtain ⟨a1, a2, a3⟩ := elt h.ok hf hj hi
    rw [r3 _ fun hx ↦ bytes _ (.inr a1) (hsc _ hx), J.get?_eff hf, ite_eq_left ((hW _).2 a1), a2, a3, new_agree h.ok he hf hj hi]
  · exact off q (fun hx ↦ b.elim (fun b ↦ b (LibcWitness.scratch_scratchRet (hlow q hx.1 hx.2))) fun b ↦ by omega) fun hx ↦ a (rt_disp (h.out_rt hx))

#guard_axioms JobIn.alone

end

end

end ProverX64V3Clmul.Whir.FnDisp
