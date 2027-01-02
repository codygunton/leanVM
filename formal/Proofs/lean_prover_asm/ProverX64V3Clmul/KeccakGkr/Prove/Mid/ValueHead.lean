module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueKit
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZero
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.JobBytes
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsLayout
public import ProverX64V3Clmul.KeccakGkr.Prove.Shape
public import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZero
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `AtInstance::value`'s dispatch: its head, and the job's memory there (x86-64)

- `c1406`: the head, `view` and the environment written (`1394`–`1405`); `c1394_step`: its edge from the tags zeroed;
- `valE`, `valM`: the job's addresses in `prove`'s frame and blocks, and its model (`VEnv`, `VModel`);
- `WorkerIdx`: what the job reads of the linked file, `WORKER_ID`'s `tls_index`, as it is at the entry of `prove`;
- `value_inv`: the job's invariant at the head; `value_src`: where a byte that the job reads lies.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At KAt)

set_option Elab.async false

@[expose] public section

/-- The frame's words at the head: the closures', `T` (code `144`, `48`), the buffer (code `0`), `view` (`[buf, 1, T]`, code `1032`) and the
environment (`[&view, &run]`, code `192`). -/
def headWords : List Write :=
  pmWords ++ [⟨0, 160, 8, .var 127⟩, ⟨0, 16, 8, .var 131⟩, ⟨0, 1056, 8, .lit 1⟩, ⟨0, 64, 8, .var 127⟩, ⟨0, 1064, 8, .var 127⟩,
    ⟨0, 208, 8, .ptr 0 1048⟩, ⟨0, 216, 8, .ptr 0 256⟩]

/-- **The dispatch's head** (directive `1406`): RBX `TOPOLOGY`'s second count, R14 `IN_TASK`'s address. -/
def c1406 : Cut2 := topoCut 1406 [(.rbx, .var 128), (.r14, .var 112)] headWords

end

public section

sym_walk w1394 := run code jt ([1406] ++ stopSites) c1394.i c1394.S

theorem w1394_ok : writesWithin w1394.S0 lim0 = true ∧ writesWithin w1394.S0 [(0, 8, 1576)] = true := by decide +kernel
theorem e1406 : edgeOkF 18 [] c1394 c1406 10 w1394.S0 lim0 = true := by decide +kernel
theorem e1406_cov : (c1394.dirty ++ lim0).all (covered [] [] c1394 c1406) = true := by decide +kernel

end

@[expose] public section

variable [Kraken.Labels]

/-- **The job's addresses** in `prove`'s frame and blocks. -/
def valE (c : Call) (g : Nat → BitVec 64) : VEnv where
  env := c.base + BitVec.ofNat 64 208
  view := c.base + BitVec.ofNat 64 1048
  run := c.base + BitVec.ofNat 64 256
  foldRef := c.base + BitVec.ofNat 64 192
  fold := c.base + BitVec.ofNat 64 592
  chunkP := c.base + BitVec.ofNat 64 184
  ai := c.base + BitVec.ofNat 64 360
  slots := g 131
  eq := g 52
  sums := g 82

/-- **The job's model**: `n / 512` tasks of `512` steps over `eq`'s table and the sums' pairs. -/
def valM (c : Call) : VModel where
  T := c.X.T
  tasks := tasksM c
  chunk := 512
  eqLen := nM c
  sumsLen := nM c
  eqv := fun t ↦ ofE ((eqM c).getD t 0)
  sumv := fun t ↦ ofE ((atM c).sums.getD (2 * t) 0)

/-- **`WORKER_ID`'s `tls_index` in the linked file**, which the job's claims read (`__tls_get_addr`'s argument): `16` bytes of data memory, constant
(`Ro`) and none that the pool or its threads use (`Used`; they may read it, as the
linker can make one index for the module), its offset word `0`; and that the dispatching thread's `WORKER_ID` cell is in its block, where
`prove`'s inline path reads it. -/
structure WorkerIdx (c : Call) : Prop where
  map : Mapped c.m0.dmem (addrOf workerIdTlsIndex) 16
  nw : NoWrap (addrOf workerIdTlsIndex) 16
  off : WordAt c.m0.dmem (addrOf workerIdTlsIndex + 8#64) 8 0
  ro : ∀ i < 16, Ro c (addrOf workerIdTlsIndex + BitVec.ofNat 64 i) ∧
    ¬ Used c.X c.lines c.m0.dmem (addrOf workerIdTlsIndex + BitVec.ofNat 64 i)
  cell : WorkerIdCell c.X
  cellNw : NoWrap c.X.cell 8

/-- **Where a byte that the job reads lies**: the frame from `184` to `1072` off the site's slots, a block of the run but the accumulators', or the
`tls_index`. -/
def ValSrc (c : Call) (g : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  (c.base.toNat + 184 ≤ q.toNat ∧ q.toNat < c.base.toNat + 1072) ∨ (∃ b ∈ blk1239 c g, InRange b.1 b.2 q) ∨ InRange (addrOf workerIdTlsIndex) 16 q

end

public section

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64}

/-- **From the tags zeroed to the dispatch's head.** -/
theorem c1394_step (hp : Placed WitnessProve.code k) (he : Entry c) {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c1406 (P1394 c) g st' (rtRel (RelC c))) st := by
  refine At2.walk hp hA w1394 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  have hg : gOf [] (c1394.envAt k g st.data) = g := funext fun _ ↦ rfl
  have hb0 : (c1394.envAt k g st.data).regions[0]? = some (c.base, 2016) := region0 hA rfl
  have hs := (hm.sameOutside_within hA.wf w1394_ok.1).mono fun p hp ↦ lim0_stack he hb0 hp
  obtain ⟨hB, hT⟩ := hA.p
  have hB' := hB.keepStack he (hm.kept_ro hA.wf) hs (fun _ h ↦ h) (mu_walk he hA rfl hm w1394_ok.2) (hm.df.trans hB.k.df)
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := id hB.run
  have hP : P1394 c g st1.data := ⟨hB', hT.keep hs fun t ht i hi hst ↦ he.block_not_stack hr List.mem_cons_self (by
    rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)) hst⟩
  have h := At2.nextF (B := c1406) (P' := P1394 c) (H' := NoH) hA hm hpc e1406 (fresh2_none (by decide))
    (fun q hq ↦ by rw [show c1406.aliases = [] from rfl] at hq; cases hq) (bound_frame (d := st1.data) (g' := gOf [] (c1394.envAt k g st.data)) he hA rfl rfl rfl)
    (covered_cov (fun _ _ ↦ rfl) e1406_cov fun _ h ↦ h) (by rw [hg]; exact hP)
  rwa [hg] at h

/-- The instance's table has an entry per step. -/
theorem eqM_size (he : Entry c) : (eqM c).size = nM c := by
  rw [show eqM c = LeanVM.Prover.eqTable c.output.instance from rfl, ProverAsm.Model.KeccakGkr.size_eqTable, he.inst]; rfl

omit [Host] in
/-- An `F192`'s limbs as words. -/
theorem f192W_of {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E} {R : BitVec 64 → Prop} (h : F192At R d a x) : F192W d a (ofE x) := by
  have hk : ∀ {b : BitVec 64} {y : LeanVM.Parameters.K}, KAt R d b y → WordAt d b 8 y.lane.toNat := fun h ↦ wordAt_of_natAt h
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [show a + BitVec.ofNat 64 (8 * 0) = a from BitVec.add_zero a]; exact hk h.1
  · exact hk h.2.1
  · exact hk h.2.2

/-- **Where each byte that the job reads lies.** -/
theorem value_src (he : Entry c) {d : MachineData} (hB : PBuf c g d) {q : BitVec 64} (hq : VRd (valE c g) (valM c) q) : ValSrc c g q := by
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hfrm : ∀ o n : Nat, 184 ≤ o → o + n ≤ 1072 → InRange (c.base + BitVec.ofNat 64 o) n q → ValSrc c g q := fun o n h1 h2 hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [add_add_ofNat]
    refine .inl ?_
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · exact hfrm 208 16 (by decide) (by decide) hq
  · exact hfrm 1048 24 (by decide) (by decide) hq
  · exact hfrm 256 24 (by decide) (by decide) hq
  · exact hfrm 192 8 (by decide) (by decide) hq
  · exact hfrm 592 32 (by decide) (by decide) hq
  · exact hfrm 184 8 (by decide) (by decide) hq
  · exact hfrm 360 24 (by decide) (by decide) hq
  · exact .inr (.inr hq)
  · refine .inr (.inl ⟨(g 52, 24 * (g 51).toNat), by simp [blk1239, keptBl], ?_⟩)
    have h1 := hB.k.eqLen.2.1
    rw [eqM_size he] at h1
    have hq : InRange (g 52) (24 * nM c) q := hq
    unfold InRange at hq ⊢
    dsimp only
    omega
  · obtain ⟨r, hr, hin⟩ := mem_capBl (size := 48) (cap := g 81) hB.ai.sumsLen.2.2 (show InRange (g 82) (48 * nM c) q from hq)
    exact .inr (.inl ⟨r, by unfold blk1239; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hr)), hin⟩)

/-- **The job's invariant at the head.** -/
theorem value_inv (he : Entry c) (hI : WorkerIdx c) {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1406 (P1394 c) g st (rtRel (RelC c))) : VInv 0 (valE c g) (valM c) st.data.dmem := by
  obtain ⟨hB, hT⟩ := hA.p
  obtain ⟨⟨lines, σc, hr⟩, hpos, hap⟩ := id hB.run
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hlt := nM_lt he
  let env := c1406.envAt k g st.data
  have hb0 : env.regions[0]? = some (c.base, 2016) := region0 hA rfl
  have hptr : ∀ o : Nat, (Sym.ptr 0 o).eval env = c.base + BitVec.ofNat 64 o := fun o ↦ by
    show env.base 0 + BitVec.ofInt 64 o = _
    rw [Env.base_eq hb0, BitVec.ofInt_natCast]
  have hw := fun {o : Nat} {v : Sym} (h : (⟨0, o, 8, v⟩ : Write) ∈ c1406.words) ↦ At2.wordAt0 hA hb0 h
  have hw' : ∀ {a : BitVec 64} {o i : Nat} {v : Sym} {x : BitVec 64}, a = c.base + BitVec.ofNat 64 o → (⟨0, o + i, 8, v⟩ : Write) ∈ c1406.words →
      v.eval env = x → WordAt st.data.dmem (a + BitVec.ofNat 64 i) 8 x.toNat := fun ha h hx ↦ by
    subst ha; subst hx
    rw [add_add_ofNat]
    exact hw h
  have hT64 : c.X.T < 2 ^ 64 := by have := hB.T57; omega
  have hnt : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ toNat_ofNat_lt h
  have hro : ∀ i < 16, st.data.dmem.get? (addrOf workerIdTlsIndex + BitVec.ofNat 64 i) = c.m0.dmem.get? (addrOf workerIdTlsIndex + BitVec.ofNat 64 i) :=
    fun i hi ↦ hr.ro_get (hI.ro i hi).1 (hI.map i hi)
  have hnwF : ∀ o n : Nat, o + n ≤ 2008 → NoWrap (c.base + BitVec.ofNat 64 o) n := fun o n h ↦ by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hmapF : ∀ o n : Nat, o + n ≤ 2016 → Mapped st.data.dmem (c.base + BitVec.ofNat 64 o) n := fun o n h i hi ↦ by
    rw [add_add_ofNat]
    exact hr.stackMapped he (he.frame_stack (by omega))
  have hnwB := hB.nw
  have heqs := eqM_size he
  have hsums := hB.ai.sumsLen
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ⟨?_, hmapF 256 24 (by decide)⟩, ?_, fun j hj ↦ ?_, ?_, ⟨?_, ?_, hmapF 360 24 (by decide)⟩, ⟨fun i hi ↦ ?_, ?_⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_, ⟨hnwF 208 16 (by decide), hnwF 1048 24 (by decide), hnwF 256 24 (by decide), hnwF 192 8 (by decide),
      hnwF 592 32 (by decide), hnwF 184 8 (by decide), hnwF 360 24 (by decide), hI.nw, ?_, ?_, hnwB⟩, fun i hi ↦ ?_, fun q hq hR ↦ ?_, ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hw' (o := 208) (v := .ptr 0 1048) rfl (by decide) (hptr 1048)
    · exact hw' (o := 208) (i := 8) (v := .ptr 0 256) rfl (by decide) (hptr 256)
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact hw' (o := 1048) (v := .var 131) rfl (by decide) rfl
    · exact hw' (o := 1048) (i := 8) (v := .lit 1) rfl (by decide) rfl
    · exact hw' (o := 1048) (i := 16) (v := .var 127) rfl (by decide) hB.T
  · exact hw' (o := 256) (i := 16) (v := .ptr 0 192) rfl (by decide) (hptr 192)
  · have := hw (o := 192) (v := .ptr 0 592) (by decide); rwa [show (Sym.ptr 0 592).eval env = _ from hptr 592] at this
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact hw' (o := 592) (v := .ptr 0 184) rfl (by decide) (hptr 184)
    · exact hw' (o := 592) (i := 8) (v := .var 52) rfl (by decide) rfl
    · exact hw' (o := 592) (i := 16) (v := .var 53) rfl (by decide) (by show g 53 = _; rw [hB.k.eqLen.1, heqs]; rfl)
    · exact hw' (o := 592) (i := 24) (v := .ptr 0 360) rfl (by decide) (hptr 360)
  · have := hw (o := 184) (v := .var 122) (by decide); rwa [show (Sym.var 122).eval env = _ from hB.chunk] at this
  · exact hw' (o := 360) (i := 8) (v := .var 82) rfl (by decide) rfl
  · have := hw' (a := c.base + BitVec.ofNat 64 360) (o := 360) (i := 16) (v := .var 83) rfl (by decide) hsums.2.1
    rwa [hnt (by omega)] at this
  · rw [hro i hi]; exact hI.map i hi
  · refine hI.off.of_agree fun i hi ↦ ?_
    rw [show addrOf workerIdTlsIndex + 8#64 + BitVec.ofNat 64 i = addrOf workerIdTlsIndex + BitVec.ofNat 64 (8 + i) from add_add_ofNat _ 8 i]
    exact hro _ (by omega)
  · have ht' : t < (eqM c).toList.length := by rw [Array.length_toList, heqs]; exact ht
    have := hB.k.eq.2.2.2 t ht'
    rw [show BitVec.ofNat 64 ((g 52).toNat + 24 * t) = g 52 + BitVec.ofNat 64 (24 * t) by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]] at this
    have h := f192W_of this
    rw [show (eqM c).toList[t] = (eqM c).getD t 0 by simp [Array.getD, show t < (eqM c).size by rw [heqs]; exact ht]] at h
    exact h
  · have ht : t < nM c := ht
    have := hB.ai.sums.2 (2 * t) (by rw [hsums.1]; omega)
    rw [show BitVec.ofNat 64 ((g 82).toNat + 24 * (2 * t)) = g 82 + BitVec.ofNat 64 (48 * t) by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; congr 2; omega] at this
    exact f192W_of this
  · have := hB.k.eq.2.2.1
    rw [Array.length_toList, heqs] at this
    exact this
  · have := hB.ai.sums.1
    rw [hsums.1] at this
    show (g 82).toNat + 48 * nM c ≤ 2 ^ 64
    omega
  · exact (hr.block_off List.mem_cons_self (inRange_of_lt _ hi)).2
  · have hq : InRange (g 131) (128 * c.X.T) q := hq
    have hns := he.block_not_stack hr List.mem_cons_self hq
    rcases value_src he hB hR with ⟨h1, h2⟩ | ⟨b, hb, hin⟩ | h
    · exact hns (frame_scratch he (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega))
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp hap).1 b hb) hnwB (hr.blockNw (List.mem_cons_of_mem _ hb)) hin hq
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
      exact (hr.roByte (hI.ro j hj).1 (hI.map j hj)).2 _ List.mem_cons_self hq
  · show tasksM c * 512 ≤ nM c ∧ tasksM c * 512 ≤ nM c
    rw [tasksM_eq he]
    exact ⟨Nat.div_mul_le_self _ _, Nat.div_mul_le_self _ _⟩

/-- The model's tasks are the seam's: their XOR is the accumulator `accM`. -/
theorem valM_acc (he : Entry c) : fold uxor uzero ((List.range (valM c).tasks).map (valM c).tv) = accM c := by
  rw [accM_eq]
  refine congrArg _ (List.map_congr_left fun i _ ↦ ?_)
  show fold uxor uzero _ = taskV c i
  unfold taskV
  rw [chunkM_eq he]
  rfl

end

#guard_axioms c1394_step
#guard_axioms value_inv
#guard_axioms valM_acc

end ProverX64V3Clmul.KeccakGkr.Prove
