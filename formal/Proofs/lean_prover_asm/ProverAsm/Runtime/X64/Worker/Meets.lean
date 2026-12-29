module

public import ProverAsm.Runtime.X64.Worker.Start
public import ProverAsm.Runtime.X64.Worker.Shim
public import ProverAsm.Runtime.X64.Worker.Main

/-!
# A pool worker's start meets its effect

`worker_meets`: `thread_start`, created with the hand `workerHand` in a memory that is `Ready`, meets `Ran`: it reaches
its first wait or a stop entry, and has then done all that `WorkerDid` says, however the other threads run; when
no other thread runs in between, `Ran` says how it left the rest too. `worker_run` joins the three functions: `Start`,
`Shim`, `Main`.
-/

namespace ProverAsm.Runtime.Worker

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)

@[expose] public section

/-- **What the creator owes a worker's start**, in the memory `d` where it is created with the start block at `arg`, the
runtime at `σ`, its thread-locals at `tb`, its RSP `sp` with `n` bytes of stack below:

- the block, live; its third word the closure's vtable; the closure's first words `0`; the count of the `Thread` one
  more than the creator's references; the entry's `Once` word incomplete; the worker's number below the array's
  length; the name, if there is one, at least one byte;
- the image: the vtables' calls, the GOT slots, the `tls_index`es' offset words `0`;
- the places of the hand (`workerHand`): data memory, none of it the runtime's, none of it the new thread's, and apart
  from each other; aligned words shared; the GOT slots off what the thread writes. -/
structure ReadyAt [Kraken.Labels] (H : Hand Nat) (t cl pool num arr e np : BitVec 64) (nl nT n off : Nat)
    (tb sp arg : BitVec 64) (σ : RtState) (d : DataMem) : Prop where
  live : (arg, 24) ∈ σ.live
  vt : WordAt d (arg + 16#64) 8 (addrOf startVtableLabel).toNat
  clo : WordAt d cl 8 0 ∧ WordAt d (cl + 16#64) 8 0 ∧ WordAt d (cl + 24#64) 8 0
  count : WordAt d t 8 (H.x0 + 1)
  once : WordAt d (e + 8#64) 4 3
  num : num.toNat < nT
  name : np ≠ 0#64 → 1 ≤ nl
  shim : WordAt d (addrOf startVtableLabel + 24#64) 8 (Kraken.label! startCallLabel).toBitVec.toNat
  handle : WordAt d (addrOf handleVtableLabel + 32#64) 8 (Kraken.label! handleClosureLabel).toBitVec.toNat
  slot : ∀ l ∈ Start.slots ++ ["pthread_key_create", "pthread_key_delete"],
    WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat
  tls : ∀ l ∈ [currentTlsIndexLabel, spawnHooksTlsIndexLabel, workerIdTlsIndexLabel], WordAt d (addrOf l + 8#64) 8 0
  mem : ∀ q, H.own q ∨ H.ro q ∨ H.atom q →
    (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ ThreadMem tb off sp n q
  thr : ∀ q, ThreadMem tb off sp n q → GotApart q 1
  ro : ∀ q, H.own q → ¬ H.ro q ∧ ¬ H.atom q
  atom : ∀ q, H.ro q → ¬ H.atom q
  got : ∀ q, H.own q ∨ H.atom q → GotApart q 1
  slotOff : ∀ q, H.ro q → ¬ TlsSlot q
  own_apart : Apart arg 24 e 12
  atom_apart : Apart t 8 (addrOf dtorsKeyLabel) 8
  align : t.toNat % 8 = 0 ∧ (addrOf dtorsKeyLabel).toNat % 8 = 0
  t_pos : t ≠ 0#64 ∧ t.toNat + 48 ≤ 2 ^ 64
  wrap : NoWrap e 12 ∧ NoWrap cl 64 ∧ NoWrap (pool + 576#64) 16 ∧
    NoWrap np (nl) ∧ ∀ r ∈ startTables, NoWrap r.1 r.2

/-- `ReadyAt`, for the hand and the places of a worker. -/
abbrev Ready [Kraken.Labels] (x0 n off : Nat) (tb sp arg : BitVec 64) (σ : RtState) (d : DataMem) : Prop :=
  ReadyAt (workerHand x0 arg d) (tOf arg d) (cloOf arg d) (poolOf arg d) (numOf arg d) (arrOf arg d) (entryOf arg d)
    (nameOf arg d) (wordOf d (tOf arg d + 32#64) 8) (wordOf d (poolOf arg d + 584#64) 8) n off tb sp arg σ d

/-- **The hand, by its places**: `H` is the hand of the worker `num` whose block at `arg` leads to them in `d`. -/
structure Places [Kraken.Labels] (H : Hand Nat) (t cl pool num arr e np : BitVec 64) (nl nT : Nat) (arg : BitVec 64)
    (d : DataMem) : Prop where
  own : H.own = InWords [(arg, 24), (e, 12)]
  ro : H.ro = InWords ([(cl, 64), (t + 16#64, 24), (np, nl), (pool + 576#64, 16)] ++ startTables)
  atom : H.atom = InWords [(t, 8), (addrOf dtorsKeyLabel, 8)]
  x0 : H.x0 ≤ 1
  rely : H.rely = StartRely t
  guar : H.guar = StartGuar
  wait : H.wait = (pool, 8)
  entry : e = Main.entryAt arr num
  t_word : WordAt d arg 8 t.toNat
  clo_word : WordAt d (arg + 8#64) 8 cl.toNat
  pool_word : WordAt d (cl + 32#64) 8 pool.toNat
  num_word : WordAt d (cl + 40#64) 8 num.toNat
  arr_word : WordAt d (pool + 576#64) 8 arr.toNat
  len_word : WordAt d (pool + 584#64) 8 nT
  name_word : WordAt d (t + 24#64) 8 np.toNat
  size_word : WordAt d (t + 32#64) 8 nl

/-- The thread-locals that a start changes: `CURRENT`, `ID`, `SPAWN_HOOKS`, `WORKER_ID` and `IN_TASK`. -/
abbrev started [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(tb + addrOf currentDtpoffLabel, 8), (tb + addrOf threadIdDtpoffLabel, 8), (spawnHooksCell tb, 16),
    (tb + addrOf workerIdDtpoffLabel, 8), (tb + addrOf inTaskDtpoffLabel, 1)]

/-- The others, which it leaves as the image made them: `SCRATCH`, and std's list of destructors. -/
abbrev idle [Kraken.Labels] (tb : BitVec 64) (off : Nat) : List (BitVec 64 × Nat) :=
  [(scratchCell tb off, scratchCellBytes), (tb + addrOf dtorsListDtpoffLabel, 32)]

/-- **What a worker's start did**, from the runtime `σ1` and the memory `d1` it was created in, to `σ'` and `d'`, when
no other thread ran, the creator holding `x0` references to the `Thread`: the runtime is in place, names the same
threads and left the hole alone, and no byte was unmapped; the worker's handle is published, `WORKER_ID` and `IN_TASK`
are set, its `Thread`'s count is one higher; the live blocks are those of `σ1` without the start block, and the runtime
took nothing else; `SCRATCH` is as it was made; the memory changed only in the runtime's, the cells `started`, the
thread's stack, the start block, the count, the entry's first 12 bytes and `DTORS`. -/
structure RanAt [Kraken.Labels] (rt : Runtime) (x0 : Nat) (t num e : BitVec 64) (n off : Nat) (tb sp arg : BitVec 64)
    (σ1 : RtState) (d1 : DataMem) (σ' : RtState) (d' : DataMem) : Prop where
  rt : RtAt rt σ' d'
  threads : SameThreads σ1 σ'
  kept : Kept d1 d'
  published : WordAt d' e 8 t.toNat ∧ WordAt d' (e + 8#64) 4 0
  worker : WordAt d' (tb + addrOf workerIdDtpoffLabel) 8 num.toNat ∧
    WordAt d' (tb + addrOf inTaskDtpoffLabel) 1 1
  count : WordAt d' t 8 (x0 + 2)
  live : σ'.live = σ1.live.erase (arg, 24)
  own : ∀ q, σ'.own q → σ1.own q ∨ (d1.get? q).isNone ∨ InRange arg 24 q
  hole : ∀ q, InHole q → (d1.get? q).isNone → (d'.get? q).isNone
  scratch : ∀ q, InRange (scratchCell tb off) scratchCellBytes q → d'.get? q = d1.get? q ∧ ¬ σ'.own q
  same : SameOutside d1 d' fun q ↦ σ1.own q ∨ (d1.get? q).isNone ∨ InWords (started tb) q ∨
    InRange (sp - BitVec.ofNat 64 n) (n + 8) q ∨ InRange arg 24 q ∨ InRange t 8 q ∨ InRange e 12 q ∨
    InRange (addrOf dtorsKeyLabel) 8 q

/-- `RanAt`, for the places of a worker. -/
abbrev Ran [Kraken.Labels] (rt : Runtime) (x0 n off : Nat) (tb sp arg : BitVec 64) (σ1 : RtState) (d1 : DataMem)
    (σ' : RtState) (d' : DataMem) : Prop :=
  RanAt rt x0 (tOf arg d1) (numOf arg d1) (entryOf arg d1) n off tb sp arg σ1 d1 σ' d'

/-- The pinned functions that a worker's start runs, each at its place in the program. -/
structure Code [Host] (k kl ks kh kr kd kv km ki kc : Nat) : Prop where
  start : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ThreadStart.code k
  lazy : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.LazyKeyInit.code kl
  shim : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks
  hooks : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh
  register : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr
  drop : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd
  slice : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DropHookSlice.code kv
  main : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code km
  init : NativeRustcX64.Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki
  handle : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.OnceThreadHandle.code kc

end

public section

/-- A word of data memory, by its address. -/
theorem word_self {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) : WordAt d a 8 (wordAddr d a).toNat := by
  unfold wordAddr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide))]
  exact wordAt_self h

theorem mapped_sub {d : DataMem} {a : BitVec 64} {N o k : Nat} (h : ∀ i < N, (d.get? (a + BitVec.ofNat 64 i)).isSome)
    (ho : o + k ≤ N) : Mapped d (a + BitVec.ofNat 64 o) k := fun i hi ↦ by
  rw [addr_add]
  exact h _ (by omega)

theorem not_in {a b : BitVec 64} {x y i : Nat} (ha : NoWrap a x) (hb : NoWrap b y) (h : Apart a x b y) (hi : i < x) :
    ¬ InRange b y (a + BitVec.ofNat 64 i) := not_inRange_of_apart ha hb h (inRange_at ha hi)

section
variable [Kraken.Labels] {H : Hand Nat} {t cl pool num arr e np : BitVec 64} {nl nT : Nat} {arg : BitVec 64}
  {d : DataMem}

/-- The hand's shared words, and its rules. -/
theorem Places.shares (hP : Places H t cl pool num arr e np nl nT arg d) : Shares H t where
  atom q := by
    rw [hP.atom]
    refine ⟨fun ⟨r, hr, hq⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨_, List.mem_cons_self .., h⟩)
      fun h ↦ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl hq
    · exact .inr hq
  rely _ _ _ _ h := by rwa [hP.rely] at h
  guar _ _ h := by rwa [hP.guar]

end

section
variable [Host] {rt : Runtime} {Pk : PthreadKeys} {I : OneThread Nat → OneThread Nat → Prop}
  {n off B k kl ks kh kr kd kv km ki kc : Nat} {tb sp arg : BitVec 64} {σ1 : RtState} {m : MachineData}
  {End : OneThread Nat → Prop} {H : Hand Nat} {t cl pool num arr e np : BitVec 64} {nl nT : Nat}

/-- The bytes the thread starts with. -/
abbrev first [Kraken.Labels] (H : Hand Nat) (n off : Nat) (tb sp q : BitVec 64) : Prop :=
  ThreadMem tb off sp n q ∨ H.own q

/-- **The setting of a start**, whether the others run or not. -/
theorem ready_setting (hpre : ∀ σ, rt.pre σ) (hP : Places H t cl pool num arr e np nl nT arg m.dmem)
    (hF : ReadyAt H t cl pool num arr e np nl nT n off tb sp arg σ1 m.dmem)
    (hI : ∀ c c', RtAt rt c.rt c.st.data.dmem → I c c' → Others rt Pk H c c') :
    Setting rt Pk H I (first H n off tb sp) where
  others := hI
  ro q hq := hq.elim (fun h ↦ ⟨fun h' ↦ (hF.mem q (.inr (.inl h'))).2.2 h, fun h' ↦ (hF.mem q (.inr (.inr h'))).2.2 h⟩)
    (hF.ro q)
  atom := hF.atom
  got q hq := hq.elim (hF.thr q) fun h ↦ hF.got q (.inl h)
  slot := hF.slotOff
  guar _ _ h := hP.shares.guar_same fun i hi ↦ h _ (hP.shares.dtors i hi)
  dtors := hP.shares.dtors
  pre := hpre

/-- **The first cut.** -/
theorem ready_ok {pc : Int64} (hP : Places H t cl pool num arr e np nl nT arg m.dmem)
    (hE : ThreadEntry rt n off tb sp arg σ1 m)
    (hF : ReadyAt H t cl pool num arr e np nl nT n off tb sp arg σ1 m.dmem) :
    Ok rt Pk H I (first H n off tb sp) σ1 m.dmem (first H n off tb sp)
      (Know m.dmem H.x0 t 1 none) ⟨⟨m, pc⟩, σ1, first H n off tb sp, H.x0, fun _ ↦ False, fun _ ↦ False⟩ := by
  obtain ⟨-, -, -, -, hdf, -, -, -, -, hmem, hrt⟩ := hE
  have ho : ∀ q, H.own q ∨ H.ro q ∨ H.atom q →
      (m.dmem.get? q).isSome ∧ ¬ σ1.own q := fun q hq ↦ ⟨(hF.mem q hq).1, (hF.mem q hq).2.1⟩
  refine ⟨fun _ h ↦ h, fun _ ↦ .rfl, hrt, fun q hq ↦ ?_, fun _ _ ↦ rfl, ⟨Nat.le_refl _, hF.count,
      ⟨Nat.le_refl _, hP.x0⟩, fun i hi ↦ ?_,
      nofun, fun _ _ h ↦ h⟩,
    hdf, fun _ ↦ ⟨rfl, Since.refl⟩, fun _ h _ ↦ h, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  · rcases hq with (hq | hq) | hq
    · exact hmem q hq
    · exact ho q (.inl hq)
    · exact ho q (.inr hq)
  · exact (ho _ (.inr (.inr ((hP.shares.atom _).mpr (.inr (inRange_at (noWrap_aligned hF.align.2) hi)))))).1

/-- **The start of a pool worker**: `thread_start`, the closure's shim, the body, up to the first wait. A library
call takes the runtime's `budget` of the stack. -/
theorem worker_run (hC : Code k kl ks kh kr kd kv km ki kc)
    (hP : Places H t cl pool num arr (Main.entryAt arr num) np nl nT arg m.dmem)
    (hE : ThreadEntry rt (80 + B) off tb sp arg σ1 m)
    (hF : ReadyAt H t cl pool num arr (Main.entryAt arr num) np nl nT (80 + B) off tb sp arg σ1 m.dmem)
    (hnz : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0)
    (hT : 344 + rt.budget ≤ B) (hB : 472 ≤ B)
    (hs : Setting rt Pk H I (first H (80 + B) off tb sp))
    (cont : ∀ w c', Ok rt Pk H I (first H (80 + B) off tb sp) σ1 m.dmem
        (fun q ↦ first H (80 + B) off tb sp q ∧ ¬ InRange arg 24 q) (Know m.dmem H.x0 t 2 (some w)) c' →
      AtomicAt Host.exe [H.wait] c'.st →
      WordAt c'.st.data.dmem (tb + addrOf workerIdDtpoffLabel) 8 num.toNat →
      WordAt c'.st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 1 →
      WordAt c'.st.data.dmem (tb + addrOf currentDtpoffLabel) 8 (t + 16#64).toNat →
      WordAt c'.st.data.dmem (Main.entryAt arr num) 8 t.toNat →
      WordAt c'.st.data.dmem ((Main.entryAt arr num) + 8#64) 4 0 →
      (∀ r ∈ idle tb off, ∀ i < r.2, c'.st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) =
        m.dmem.get? (r.1 + BitVec.ofNat 64 i)) →
      (∃ m0, Stk (fun q ↦ first H (80 + B) off tb sp q ∧ ¬ InRange arg 24 q) m0 (128 + (B - 304)) ∧
        Main.AtLoop km m0 tb pool num m.dmem c'.st) →
      Runs rt Pk tb H I (Counted t) End c') :
    Runs rt Pk tb H I (Counted t) End
      ⟨⟨m, Host.addrOf (k + 0)⟩, σ1, first H (80 + B) off tb sp, H.x0, fun _ ↦ False, fun _ ↦ False⟩ := by
  have h0 := ready_ok (rt := rt) (Pk := Pk) (I := I) (pc := Host.addrOf (k + 0)) hP hE hF
  obtain ⟨-, hdi, hsp, hal, -, hle, htop, hI0, hoff, -, hrt⟩ := hE
  obtain ⟨hcell, hpw, zcur, zid, zhk, ohk, -, -, -⟩ := hI0
  have hS : Shares H t := hP.shares
  obtain ⟨-, naw, ha0, -, -, -⟩ := hrt.2.1.2.2 (arg, 24) hF.live
  obtain ⟨nwe, nwc, nwp, nwn, nwt⟩ := hF.wrap
  -- The hand's places.
  have oA : ∀ i < 24, H.own (arg + BitVec.ofNat 64 i) := fun i hi ↦
    by rw [hP.own]; exact ⟨(arg, 24), List.mem_cons_self .., inRange_at naw hi⟩
  have oE : ∀ i < 12, H.own ((Main.entryAt arr num) + BitVec.ofNat 64 i) := fun i hi ↦
    by rw [hP.own]; exact ⟨(Main.entryAt arr num, 12), List.mem_cons_of_mem _ (List.mem_singleton_self _),
      inRange_at nwe hi⟩
  have hro : ∀ r ∈ [(cl, 64), (t + 16#64, 24), (np, nl), (pool + 576#64, 16)] ++ startTables,
      NoWrap r.1 r.2 → ∀ i < r.2, H.ro (r.1 + BitVec.ofNat 64 i) := fun r hr hw i hi ↦
    by rw [hP.ro]; exact ⟨r, hr, inRange_at hw hi⟩
  have hrt' : ∀ r ∈ startTables, ∀ i < r.2, H.ro (r.1 + BitVec.ofNat 64 i) := fun r hr ↦
    hro r (List.mem_append_right _ hr) (nwt r hr)
  have htw := hF.t_pos.2
  have nw16 : NoWrap (t + 16#64) 24 := by
    unfold NoWrap
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_add_of_lt (by omega)]
    omega
  have rC := hro (cl, 64) (by simp) nwc
  have rT := hro (t + 16#64, 24) (by simp) nw16
  have rP := hro (pool + 576#64, 16) (by simp) nwp
  -- The words that lead to them.
  have wlen : WordAt m.dmem (pool + 576#64 + BitVec.ofNat 64 8) 8 nT := by
    rw [show pool + 576#64 + BitVec.ofNat 64 8 = pool + 584#64 by bv_omega]
    exact hP.len_word
  have wn : WordAt m.dmem (t + 16#64 + BitVec.ofNat 64 8) 8 np.toNat := by
    rw [show t + 16#64 + BitVec.ofNat 64 8 = t + 24#64 by bv_omega]
    exact hP.name_word
  have wl : WordAt m.dmem (t + 16#64 + BitVec.ofNat 64 16) 8 nl := by
    rw [show t + 16#64 + BitVec.ofNat 64 16 = t + 32#64 by bv_omega]
    exact hP.size_word
  -- The thread's stack and cells.
  have hstk : ∀ q, scratchRet m (80 + B) q → InRange (sp - BitVec.ofNat 64 (80 + B)) (80 + B + 8) q := fun q hq ↦ by
    unfold scratchRet at hq
    rwa [hsp] at hq
  have nws : NoWrap (sp - BitVec.ofNat 64 (80 + B)) (80 + B + 8) := by
    unfold NoWrap
    rw [toNat_sub_of_le hle]
    omega
  have hk : Stk (first H (80 + B) off tb sp) m (80 + B) :=
    ⟨by rw [hsp]; exact hle, by rw [hsp]; exact htop, by rw [hsp]; exact hal, fun q hq ↦ .inl (.inr (hstk q hq))⟩
  have cM : ∀ r ∈ tlsCells tb off, ∀ i < r.2, ThreadMem tb off sp (80 + B) (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦
    .inl ⟨r, hr, inRange_at (hcell r hr).2 hi⟩
  have cS : ∀ r ∈ tlsCells tb off, ∀ i < r.2, ¬ scratchRet m (80 + B) (r.1 + BitVec.ofNat 64 i) := fun r hr i hi hq ↦
    not_in (hcell r hr).2 nws (hoff r hr) hi (hstk _ hq)
  have oS : ∀ q, H.own q → ¬ scratchRet m (80 + B) q := fun q hq h' ↦
    (hF.mem q (.inl hq)).2.2 (.inr (hstk q h'))
  have oC : ∀ r ∈ tlsCells tb off, ∀ q, H.own q → ¬ InRange r.1 r.2 q := fun r hr q hq h' ↦
    (hF.mem q (.inl hq)).2.2 (.inl ⟨r, hr, h'⟩)
  have cA : ∀ r ∈ tlsCells tb off, ∀ i < r.2, ¬ InRange arg 24 (r.1 + BitVec.ofNat 64 i) := fun r hr i hi hq ↦
    (hF.mem _ (.inl (by rw [hP.own]; exact ⟨(arg, 24), List.mem_cons_self .., hq⟩))).2.2 (cM r hr i hi)
  have mcur : (Start.curC tb, 8) ∈ tlsCells tb off := by simp [tlsCells]
  have mid : (Start.idC tb, 8) ∈ tlsCells tb off := by simp [tlsCells]
  have mhk : (spawnHooksCell tb, 16) ∈ tlsCells tb off := by simp [tlsCells]
  have mwid : (tb + addrOf workerIdDtpoffLabel, 8) ∈ tlsCells tb off := by simp [tlsCells]
  have mitk : (tb + addrOf inTaskDtpoffLabel, 1) ∈ tlsCells tb off := by simp [tlsCells]
  have midle : ∀ r ∈ idle tb off, r ∈ tlsCells tb off := fun _ hr ↦ List.mem_append_right (started tb) hr
  obtain ⟨p1, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨p2, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨p3, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨p4, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨p5, -⟩ := List.pairwise_cons.mp hpw
  -- `thread_start`.
  have hR : Ranges H (first H (80 + B) off tb sp) m (80 + B) (Start.ws tb arg)
      (Start.rs t) := by
    have aC : ∀ r ∈ tlsCells tb off, 0 < r.2 → Apart arg 24 r.1 r.2 := fun r hr h0 ↦
      apart_of_off (by decide) h0 naw (hcell r hr).2 fun i hi ↦ oC r hr _ (oA i hi)
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr
      ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · simp only [Start.ws, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact fun i hi ↦ .inr (oA i hi)
      · exact fun i hi ↦ .inl (cM _ mcur i hi)
      · exact fun i hi ↦ .inl (cM _ mid i hi)
    · simp only [Start.ws, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact fun i hi ↦ oS _ (oA i hi)
      · exact cS _ mcur
      · exact cS _ mid
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact aC _ mcur (Nat.succ_pos 7)
      · exact aC _ mid (Nat.succ_pos 7)
    · obtain rfl := List.mem_singleton.mp hr
      exact p1 _ (by simp)
    · simp only [Start.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact rT
      all_goals exact hrt' _ (by simp [startTables])
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [Start.ws, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨naw, Nat.succ_pos 23⟩
        · exact ⟨(hcell _ mcur).2, Nat.succ_pos 7⟩
        · exact ⟨(hcell _ mid).2, Nat.succ_pos 7⟩
      · simp only [Start.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨nw16, Nat.succ_pos 23⟩
        · exact ⟨nwt _ (by simp [startTables]), Nat.succ_pos 31⟩
        all_goals exact ⟨nwt _ (by simp [startTables]), Nat.succ_pos 7⟩
  have hI : Start.Img H.ro m.dmem t np
      (nl) :=
    ⟨hF.shim, fun l hl ↦ hF.slot l (List.mem_append_left _ hl), wn, wl, fun h ↦ ⟨hF.name h, nwn,
      hro (np, nl) (by simp) nwn⟩⟩
  have hL : LazyKey.Img H.ro m.dmem := by
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, hF.slot _ (by simp), hF.slot _ (by simp)⟩ <;>
    · simp only [LazyKey.rds, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      all_goals first
        | exact nwt _ (by simp [startTables, LazyKey.dtors, dtorsKeyLabel])
        | exact hrt' _ (by simp [startTables, LazyKey.dtors, dtorsKeyLabel])
  have nwd : NoWrap (addrOf dtorsKeyLabel) 8 := noWrap_aligned hF.align.2
  have hD : LazyKey.KeyWord H.atom :=
    ⟨fun q hq ↦ (hS.atom q).mpr (.inr hq), fun q hq ↦ hF.got q (.inr ((hS.atom q).mpr (.inr hq))), hF.align.2⟩
  have hgt : ∀ q, InRange t 8 q → GotApart q 1 := fun q hq ↦
    hF.got q (.inr ((hS.atom q).mpr (.inl hq)))
  have tix : ∀ l, (addrOf l, 16) ∈ startTables → (∀ q, InRange (addrOf l) 16 q → H.ro q) ∧
      NoWrap (addrOf l) 16 := fun l hl ↦ ⟨fun q hq ↦ by rw [hP.ro]; exact ⟨_, List.mem_append_right _ hl, hq⟩, nwt _ hl⟩
  obtain ⟨tc1, tc2⟩ := tix currentTlsIndexLabel (by simp [startTables])
  obtain ⟨th1, th2⟩ := tix spawnHooksTlsIndexLabel (by simp [startTables])
  obtain ⟨tw1, tw2⟩ := tix workerIdTlsIndexLabel (by simp [startTables])
  refine Start.to_key (cl := cl) hs hS h0 hk (by omega) hR hI hC.start hC.lazy hL hD hF.align.1 hgt
    hF.atom_apart tc1 tc2 (hF.tls _ (by simp)) hdi (fun o ho ↦ ?_) zcur zid rfl fun w c1 h1 hpc1 hA1 ↦ ?_
  · simp only [Start.blkW, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact at0 hP.t_word
    · exact hP.clo_word
    · exact hF.vt
  refine Start.to_name hs hS.stable h1 hk (by omega) hR hI hC.start hA1 hpc1 fun c2 h2 hpc2 hA2 ↦ ?_
  refine Start.to_shim hs hS h2 hk (by omega) hR hI hC.start hA2 hpc2 hF.align.1 hgt hF.atom_apart nwd ha0 hF.live
    fun c3 h3 hpc3 hdi3 hk3 hr3 cur3 same3 ↦ ?_
  -- The ranges of the two other functions.
  have hsn : (rspOf m).toNat = sp.toNat := by rw [hsp]
  have hr3n : (rspOf c3.st.data).toNat = sp.toNat - 80 := by rw [hr3, toNat_sub_of_le (by omega), hsn]
  have sub3 : ∀ S, S ≤ B → ∀ q, scratchRet c3.st.data S q → scratchRet m (80 + B) q := fun S hS q hq ↦ by
    rw [scratchRet_iff (by omega) (by omega)] at hq
    rw [scratchRet_iff (by omega) (by omega)]
    omega
  have eA : ∀ i < 12, ¬ InRange arg 24 ((Main.entryAt arr num) + BitVec.ofNat 64 i) := fun i hi ↦
    not_in nwe naw (Or.symm hF.own_apart) hi
  have mkR : ∀ (m' : MachineData) (S : Nat) (ws rs : List (BitVec 64 × Nat)),
      (∀ q, scratchRet m' S q → scratchRet m (80 + B) q) →
      (∀ r ∈ ws, (r ∈ tlsCells tb off ∧ 0 < r.2) ∨ r = ((Main.entryAt arr num), 12)) →
      ws.Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) →
      (∀ r ∈ rs, NoWrap r.1 r.2 ∧ 0 < r.2 ∧ ∀ i < r.2, H.ro (r.1 + BitVec.ofNat 64 i)) →
      Ranges H (fun q ↦ first H (80 + B) off tb sp q ∧ ¬ InRange arg 24 q) m' S ws
        rs := by
    intro m' S ws rs h1 h2 h3 h4
    refine ⟨fun r hr i hi ↦ ?_, fun r hr i hi hq ↦ ?_, h3, fun r hr ↦ (h4 r hr).2.2, fun r hr ↦ ?_⟩
    · rcases h2 r hr with ⟨h5, -⟩ | rfl
      · exact ⟨.inl (cM r h5 i hi), cA r h5 i hi⟩
      · exact ⟨.inr (oE i hi), eA i hi⟩
    · rcases h2 r hr with ⟨h5, -⟩ | rfl
      · exact cS r h5 i hi (h1 _ hq)
      · exact oS _ (oE i hi) (h1 _ hq)
    · rcases List.mem_append.mp hr with hr | hr
      · rcases h2 r hr with ⟨h5, h6⟩ | rfl
        · exact ⟨(hcell r h5).2, h6⟩
        · exact ⟨nwe, Nat.succ_pos 11⟩
      · exact ⟨(h4 r hr).1, (h4 r hr).2.1⟩
  -- What `thread_start` left.
  have keep3 : ∀ r, (r ∈ tlsCells tb off ∧ Apart (Start.curC tb) 8 r.1 r.2 ∧ Apart (Start.idC tb) 8 r.1 r.2) ∨
      r = ((Main.entryAt arr num), 12) → ∀ i < r.2, c3.st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) =
        m.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
    intro r hr i hi
    have hnws : ∀ q, ¬ InRange arg 24 q → ¬ InRange (Start.curC tb) 8 q → ¬ InRange (Start.idC tb) 8 q →
        ¬ InWords (Start.ws tb arg) q := fun q a1 a2 a3 ⟨x, hx, hq⟩ ↦ by
      simp only [Start.ws, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact a1 hq
      · exact a2 hq
      · exact a3 hq
    rcases hr with ⟨h5, h6, h7⟩ | rfl
    · exact same3 _ (.inl (cM r h5 i hi)) (cA r h5 i hi)
        (fun h' ↦ cS r h5 i hi (Start.scr_ret (by omega) (by omega) h'))
        (hnws _ (cA r h5 i hi) (not_in (hcell r h5).2 (hcell _ mcur).2 (Or.symm h6) hi)
          (not_in (hcell r h5).2 (hcell _ mid).2 (Or.symm h7) hi))
    · have ho := oE i hi
      exact same3 _ (.inr ho) (eA i hi) (fun h' ↦ oS _ ho (Start.scr_ret (by omega) (by omega) h'))
        (hnws _ (eA i hi) (oC _ mcur _ ho) (oC _ mid _ ho))
  have hhk3 := keep3 (spawnHooksCell tb, 16) (.inl ⟨mhk, p1 _ (by simp), p2 _ (by simp)⟩)
  -- The closure's shim.
  have ro3 : ∀ {r : BitVec 64 × Nat} {o w v : Nat}, (∀ i < r.2, H.ro (r.1 + BitVec.ofNat 64 i)) →
      o + w ≤ r.2 → WordAt m.dmem (r.1 + BitVec.ofNat 64 o) w v →
      WordAt c3.st.data.dmem (r.1 + BitVec.ofNat 64 o) w v :=
    fun hr ho hw ↦ hw.of_agree fun i hi ↦ h3.ro _ (by rw [addr_add]; exact hr _ (by omega))
  refine Shim.shim_run (N := B - 176) hs hS.stable h3 hC.shim hC.hooks hC.register hC.drop hC.slice
    (hk3.mono (by omega)) (hk3.mono (by omega))
    (mkR c3.st.data _ _ _ (sub3 _ (by omega)) (fun r hr ↦ .inl (by
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨mhk, Nat.succ_pos 15⟩)) (List.pairwise_singleton _ _) fun r hr ↦ by
        obtain rfl := List.mem_singleton.mp hr
        exact ⟨nwc, Nat.succ_pos 63, rC⟩)
    (hrt' (gotAddr "__cxa_thread_atexit_impl", 8) (by simp [startTables])) hnz th1 th2 (hF.tls _ (by simp)) hdi3
    (fun o ho ↦ ?_) (ro3 (r := (cl, 64)) rC (Nat.le_of_ble_eq_true rfl) hP.pool_word)
    (ro3 (r := (cl, 64)) rC (Nat.le_of_ble_eq_true rfl) hP.num_word)
    (zhk.of_agree fun i hi ↦ hhk3 i (show i < 16 by omega)) (ohk.of_agree fun i hi ↦ ?_)
    (hpc3.trans (hC.shim.label (j := 0) rfl)) fun c4 h4 hpc4 hdi4 hsi4 hk4 hr4 _ same4 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact ro3 (r := (cl, 64)) (o := 0) rC (Nat.le_of_ble_eq_true rfl) (at0 hF.clo.1)
    · exact ro3 (r := (cl, 64)) (o := 16) rC (Nat.le_of_ble_eq_true rfl) hF.clo.2.1
    · exact ro3 (r := (cl, 64)) (o := 24) rC (Nat.le_of_ble_eq_true rfl) hF.clo.2.2
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact hhk3 (8 + i) (show 8 + i < 16 by omega)
  -- What it left.
  have hr4n : (rspOf c4.st.data).toNat = sp.toNat - 256 := by rw [hr4, toNat_sub_of_le (by omega), hr3n]; omega
  have sub4 : ∀ S, S ≤ B - 176 → ∀ q, scratchRet c4.st.data S q → scratchRet m (80 + B) q := fun S hS q hq ↦ by
    rw [scratchRet_iff (by omega) (by omega)] at hq
    rw [scratchRet_iff (by omega) (by omega)]
    omega
  have keep4 : ∀ r, (r ∈ tlsCells tb off ∧ Apart (spawnHooksCell tb) 16 r.1 r.2) ∨ r = ((Main.entryAt arr num), 12) →
      ∀ i < r.2, c4.st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) = c3.st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
    intro r hr i hi
    have hnw : ∀ q, ¬ InRange (spawnHooksCell tb) 16 q → ¬ InWords [(spawnHooksCell tb, 16)] q :=
        fun q a1 ⟨x, hx, hq⟩ ↦ by
      obtain rfl := List.mem_singleton.mp hx
      exact a1 hq
    rcases hr with ⟨h5, h6⟩ | rfl
    · exact same4 _ ⟨.inl (cM r h5 i hi), cA r h5 i hi⟩
        (fun h' ↦ cS r h5 i hi (sub3 _ (by omega) _ (Start.scr_ret (by omega) (by omega) h')))
        (hnw _ (not_in (hcell r h5).2 (hcell _ mhk).2 (Or.symm h6) hi))
    · exact same4 _ ⟨.inr (oE i hi), eA i hi⟩
        (fun h' ↦ oS _ (oE i hi) (sub3 _ (by omega) _ (Start.scr_ret (by omega) (by omega) h')))
        (hnw _ (oC _ mhk _ (oE i hi)))
  have once4 : WordAt c4.st.data.dmem ((Main.entryAt arr num) + BitVec.ofNat 64 8) 4 3 := hF.once.of_agree fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact (keep4 _ (.inr rfl) (8 + i) (show 8 + i < 12 by omega)).trans
      (keep3 _ (.inr rfl) (8 + i) (show 8 + i < 12 by omega))
  have cur4 : WordAt c4.st.data.dmem (tb + addrOf currentDtpoffLabel) 8 (t + 16#64).toNat :=
    cur3.of_agree fun i hi ↦ keep4 (Start.curC tb, 8) (.inl ⟨mcur, Or.symm (p1 (spawnHooksCell tb, 16) (by simp))⟩) i hi
  -- The body.
  have hnT : nT < 2 ^ 64 := hP.len_word.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  have aE : ∀ r ∈ tlsCells tb off, 0 < r.2 → Apart r.1 r.2 (Main.entryAt arr num) 12 := fun r hr h0 ↦
    Or.symm (apart_of_off (by decide) h0 nwe (hcell r hr).2 fun i hi ↦ oC r hr _ (oE i hi))
  have rH := hrt' (addrOf handleVtableLabel, 40) (by simp [startTables])
  have nwh := nwt (addrOf handleVtableLabel, 40) (by simp [startTables])
  refine Main.main_run (B := B - 304) (t := t) (K' := Know m.dmem H.x0 t 2 (some w)) hs hS.stable
    hS.stable h4 hC.main hC.init hC.handle (by omega) (by omega) (hk4.mono (by omega))
    (mkR c4.st.data _ _ _ (sub4 _ (by omega)) (fun r hr ↦ ?_) ?_ fun r hr ↦ ?_)
    (hpc4.trans (hC.main.label (j := 0) rfl)) hdi4 hsi4 tw1 tw2 (hF.tls _ (by simp))
    (fun i hi ↦ by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, addr_add]
      exact rH (32 + i) (show 32 + i < 40 by omega))
    (by
      have : (addrOf handleVtableLabel).toNat + 40 ≤ 2 ^ 64 := nwh
      show (addrOf handleVtableLabel + BitVec.ofNat 64 32).toNat + 8 ≤ 2 ^ 64
      rw [toNat_add_of_lt (by omega)]
      omega)
    hF.handle hP.arr_word wlen hF.num hnT once4 cur4 hF.t_pos.1
    (by omega) hF.align.1 (fun q hq ↦ (hS.atom q).mpr (.inl hq)) hgt
    (fun x d hx ↦ ⟨_, hx.count, by have := hx.le; omega⟩)
    (fun x d d' n hx hw hw' hso ↦ ?_) (hS.guar_count hF.atom_apart (noWrap_aligned hF.align.1) nwd)
    fun c5 h5 hat wid5 itk5 cur5 ent5 once5 same5 loop5 ↦ cont w c5 h5 (hP.wait ▸ hat) wid5 itk5 cur5
      ent5 once5 (fun r hr i hi ↦ ?_) ⟨c4.st.data, hk4.mono (by omega), loop5⟩
  · simp only [Main.own, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact .inl ⟨mwid, Nat.succ_pos 7⟩
    · exact .inl ⟨mitk, Nat.succ_pos 0⟩
    · exact .inl ⟨mcur, Nat.succ_pos 7⟩
    · exact .inr rfl
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr
      ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact p4 _ (by simp)
      · exact Or.symm (p1 _ (by simp))
      · exact aE _ mwid (Nat.succ_pos 7)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.symm (p1 _ (by simp))
      · exact aE _ mitk (Nat.succ_pos 0)
    · obtain rfl := List.mem_singleton.mp hr
      exact aE _ mcur (Nat.succ_pos 7)
  · simp only [Main.reads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨nwp, Nat.succ_pos 15, rP⟩
    all_goals exact ⟨nwt _ (by simp [startTables]), Nat.succ_pos 7, hrt' _ (by simp [startTables])⟩
  · have hn : n = x + 1 := hw.2.symm.trans hx.count.2
    subst hn
    exact hx.count_put (by decide) hF.atom_apart (noWrap_aligned hF.align.1) nwd hw' hso
  · -- The cells that a start does not write.
    have mr := midle r hr
    have q1 : Apart (Start.curC tb) 8 r.1 r.2 := p1 r (List.mem_append_right [_, _, _, _] hr)
    have q2 : Apart (Start.idC tb) 8 r.1 r.2 := p2 r (List.mem_append_right [_, _, _] hr)
    have q3 : Apart (spawnHooksCell tb) 16 r.1 r.2 := p3 r (List.mem_append_right [_, _] hr)
    have q4 : Apart (tb + addrOf workerIdDtpoffLabel) 8 r.1 r.2 := p4 r (List.mem_append_right [_] hr)
    have q5 : Apart (tb + addrOf inTaskDtpoffLabel) 1 r.1 r.2 := p5 r hr
    refine (same5 _ ⟨.inl (cM _ mr i hi), cA _ mr i hi⟩
      (fun h' ↦ cS _ mr i hi (sub4 _ (by omega) _ (Start.scr_ret (by omega) (by omega) h'))) ?_).trans
      ((keep4 _ (.inl ⟨mr, q3⟩) i hi).trans (keep3 _ (.inl ⟨mr, q1, q2⟩) i hi))
    rintro ⟨x, hx, hq⟩
    simp only [Main.own, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact not_in (hcell _ mr).2 (hcell _ mwid).2 (Or.symm q4) hi hq
    · exact not_in (hcell _ mr).2 (hcell _ mitk).2 (Or.symm q5) hi hq
    · exact not_in (hcell _ mr).2 (hcell _ mcur).2 (Or.symm q1) hi hq
    · exact oC _ mr _ (by
        rw [hP.own]
        exact ⟨(Main.entryAt arr num, 12), List.mem_cons_of_mem _ (List.mem_singleton_self _), hq⟩)
        (inRange_at (hcell _ mr).2 hi)

/-- No other thread runs: that is one way for them to run. -/
theorem others_alone (hP : Places H t cl pool num arr e np nl nT arg m.dmem) {c c' : OneThread Nat}
    (h : RtAt rt c.rt c.st.data.dmem) (hi : Alone c c') : Others rt Pk H c c' := by
  obtain rfl : c' = c := hi
  refine ⟨rfl, rfl, h, fun _ _ ↦ rfl, ?_, fun _ _ h ↦ h, fun _ h _ ↦ h, fun _ _ h ↦ h, rfl, rfl, fun _ _ h ↦ h⟩
  rw [hP.rely]
  exact ⟨Nat.le_refl _, fun _ h ↦ h, fun h ↦ h, fun _ _ h ↦ h⟩

/-- **What the start did**, when no other thread ran. -/
theorem ran_of (hP : Places H t cl pool num arr e np nl nT arg m.dmem)
    (hE : ThreadEntry rt n off tb sp arg σ1 m) (hF : ReadyAt H t cl pool num arr e np nl nT n off tb sp arg σ1 m.dmem)
    {key : Option (BitVec 64)} {c : OneThread Nat}
    (h : Ok rt Pk H Alone (first H n off tb sp) σ1 m.dmem (fun q ↦ first H n off tb sp q ∧ ¬ InRange arg 24 q)
      (Know m.dmem H.x0 t 2 key) c)
    (wid : WordAt c.st.data.dmem (tb + addrOf workerIdDtpoffLabel) 8 num.toNat)
    (itk : WordAt c.st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 1) (ent : WordAt c.st.data.dmem e 8 t.toNat)
    (once : WordAt c.st.data.dmem (e + 8#64) 4 0)
    (scr : ∀ r ∈ idle tb off, ∀ i < r.2, c.st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) =
      m.dmem.get? (r.1 + BitVec.ofNat 64 i)) :
    RanAt rt H.x0 t num e n off tb sp arg σ1 m.dmem c.rt c.st.data.dmem := by
  obtain ⟨hx, hsince⟩ := h.solo fun _ _ h ↦ h
  have hrt := hE.2.2.2.2.2.2.2.2.2.2
  have hcell := hE.2.2.2.2.2.2.2.1.1
  -- What the thread gave back is in the start block.
  have back : ∀ q, first H n off tb sp q ∧
      ¬ (first H n off tb sp q ∧ ¬ InRange arg 24 q) → InRange arg 24 q := fun q hq ↦
    Classical.byContradiction fun h' ↦ hq.2 ⟨hq.1, h'⟩
  have hblk : ∀ q, first H n off tb sp q ∧
      ¬ (first H n off tb sp q ∧ ¬ InRange arg 24 q) ↔ InRange arg 24 q := fun q ↦
    ⟨back q, fun hq ↦ ⟨.inr (by rw [hP.own]; exact ⟨(arg, 24), List.mem_cons_self .., hq⟩), fun h' ↦ h'.2 hq⟩⟩
  refine ⟨h.rt, hsince.thrs, hsince.kept, ⟨ent, once⟩, ⟨wid, itk⟩, ?_, hsince.freed.one hblk hF.live (fun b hb ↦ ?_)
    hrt.2.1.2.1, fun q hq ↦ (hsince.own q hq).imp id (.imp id (back q)), hsince.hole, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have := h.know.count
    rw [hx] at this
    exact this
  · obtain ⟨-, h1, -, -, h2, -⟩ := hrt.2.1.2.2 b hb
    exact ⟨h1, h2⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_off hq
    have ms : (scratchCell tb off, scratchCellBytes) ∈ tlsCells tb off := by simp [tlsCells]
    have hM : ThreadMem tb off sp n (scratchCell tb off + BitVec.ofNat 64 i) := .inl ⟨_, ms, hq⟩
    exact ⟨scr _ (List.mem_cons_self ..) i hi, (h.mem _ (.inl ⟨.inl hM, fun h' ↦
      (hF.mem _ (.inl (by rw [hP.own]; exact ⟨(arg, 24), List.mem_cons_self .., h'⟩))).2.2 hM⟩)).2⟩
  · by_cases hc : InWords (idle tb off) q
    · obtain ⟨r, hr, hq'⟩ := hc
      obtain ⟨i, hi, rfl⟩ := inRange_off hq'
      exact scr r hr i hi
    refine hsince.same q fun h' ↦ hq ?_
    rcases h' with h' | h' | ((⟨r, hr, h'⟩ | h') | h') | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · rcases List.mem_append.mp (show r ∈ started tb ++ idle tb off from hr) with hr | hr
      · exact .inr (.inr (.inl ⟨r, hr, h'⟩))
      · exact absurd ⟨r, hr, h'⟩ hc
    · exact .inr (.inr (.inr (.inl h')))
    · rw [hP.own] at h'
      obtain ⟨r, hr, h'⟩ := h'
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr (.inr (.inr (.inr (.inl h'))))
      · obtain rfl := List.mem_singleton.mp hr
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h'))))))
    · rcases (hP.shares.atom q).mp h' with h' | h'
      · exact .inr (.inr (.inr (.inr (.inr (.inl h')))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h'))))))

/-- **What the start did, however the others ran.** -/
theorem did_of (hP : Places H t cl pool num arr e np nl nT arg m.dmem)
    (hF : ReadyAt H t cl pool num arr e np nl nT n off tb sp arg σ1 m.dmem) (naw : NoWrap arg 24) {w : BitVec 64}
    {c : OneThread Nat}
    (h : Ok rt Pk H I (first H n off tb sp) σ1 m.dmem (fun q ↦ first H n off tb sp q ∧ ¬ InRange arg 24 q)
      (Know m.dmem H.x0 t 2 (some w)) c)
    (wid : WordAt c.st.data.dmem (tb + addrOf workerIdDtpoffLabel) 8 num.toNat)
    (itk : WordAt c.st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 1)
    (cur : WordAt c.st.data.dmem (tb + addrOf currentDtpoffLabel) 8 (t + 16#64).toNat)
    (ent : WordAt c.st.data.dmem e 8 t.toNat) (once : WordAt c.st.data.dmem (e + 8#64) 4 0)
    (scr : ∀ r ∈ idle tb off, ∀ i < r.2, c.st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) =
      m.dmem.get? (r.1 + BitVec.ofNat 64 i)) :
    WorkerDidAt H t num e n off tb sp arg m.dmem c := by
  have hown : ∀ q, H.own q ↔ InRange arg 24 q ∨ InRange e 12 q := fun q ↦ by
    rw [hP.own]
    refine ⟨fun ⟨r, hr, hq⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨_, List.mem_cons_self .., h⟩)
      fun h ↦ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl hq
    · exact .inr hq
  have thrA : ∀ q, ThreadMem tb off sp n q → ¬ InRange arg 24 q := fun q hq h' ↦
    (hF.mem q (.inl ((hown q).mpr (.inl h')))).2.2 hq
  refine ⟨⟨ent, once⟩, ⟨cur, wid, itk⟩, fun q hq ↦ ?_, ⟨h.know.le.1, h.know.count⟩,
    ⟨⟨_, toNat_ne (h.know.key_word w rfl).1, (h.know.key_word w rfl).2⟩, h.know.since⟩, h.ro, fun q ↦ ?_,
    fun q hq ↦ ?_⟩
  · have ms : (scratchCell tb off, scratchCellBytes) ∈ tlsCells tb off := by simp [tlsCells]
    have hM : ThreadMem tb off sp n q := .inl ⟨_, ms, hq⟩
    refine ⟨?_, (h.mem q (.inl ⟨.inl hM, thrA q hM⟩)).2⟩
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact scr _ (List.mem_cons_self ..) i hi
  · rw [h.mine q]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.imp id fun h1 ↦ ((hown q).mp h1).resolve_left h2, fun h1 ↦ ?_⟩
    rcases h1 with h1 | h1
    · exact ⟨.inl h1, thrA q h1⟩
    · exact ⟨.inr ((hown q).mpr (.inr h1)), not_inRange_of_apart hF.wrap.1 naw (Or.symm hF.own_apart) h1⟩
  · rcases h.wrote q hq with (h1 | h1) | h1
    · exact .inl h1
    · exact .inr (((hown q).mp h1).imp id .inl)
    · exact .inr (.inr (.inr ((hP.shares.atom q).mp h1)))

/-- **The hand's places are `workerHand`'s.** -/
theorem hand_places {x0 : Nat} (hx : x0 ≤ 1) {d : DataMem} (hF : Ready x0 n off tb sp arg σ1 d) (hA : NoWrap arg 24) :
    Places (workerHand x0 arg d) (tOf arg d) (cloOf arg d) (poolOf arg d) (numOf arg d) (arrOf arg d) (entryOf arg d)
      (nameOf arg d) (wordOf d (tOf arg d + 32#64) 8) (wordOf d (poolOf arg d + 584#64) 8) arg d := by
  have eO : (workerHand x0 arg d).own = InWords [(arg, 24), (entryOf arg d, 12)] := rfl
  have eR : (workerHand x0 arg d).ro = InWords ([(cloOf arg d, 64), (tOf arg d + 16#64, 24),
      (nameOf arg d, wordOf d (tOf arg d + 32#64) 8), (poolOf arg d + 576#64, 16)] ++ startTables) := rfl
  have own : ∀ i < 24, (d.get? (arg + BitVec.ofNat 64 i)).isSome := fun i hi ↦
    (hF.mem _ (.inl (by rw [eO]; exact ⟨(arg, 24), List.mem_cons_self .., inRange_at hA hi⟩))).1
  have ro : ∀ r ∈ [(cloOf arg d, 64), (tOf arg d + 16#64, 24), (nameOf arg d, wordOf d (tOf arg d + 32#64) 8),
      (poolOf arg d + 576#64, 16)], NoWrap r.1 r.2 → ∀ i < r.2, (d.get? (r.1 + BitVec.ofNat 64 i)).isSome :=
    fun r hr hw i hi ↦ (hF.mem _ (.inr (.inl (by rw [eR]; exact ⟨r, List.mem_append_left _ hr, inRange_at hw hi⟩)))).1
  have nw16 : NoWrap (tOf arg d + 16#64) 24 := by
    have := hF.t_pos.2
    unfold NoWrap
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_add_of_lt (by omega)]
    omega
  have mC := ro (cloOf arg d, 64) (by simp) hF.wrap.2.1
  have mT := ro (tOf arg d + 16#64, 24) (by simp) nw16
  have mP := ro (poolOf arg d + 576#64, 16) (by simp) hF.wrap.2.2.1
  have t24 : tOf arg d + 16#64 + BitVec.ofNat 64 8 = tOf arg d + 24#64 := by
    generalize tOf arg d = t
    bv_omega
  have t32 : tOf arg d + 16#64 + BitVec.ofNat 64 16 = tOf arg d + 32#64 := by
    generalize tOf arg d = t
    bv_omega
  have p584 : poolOf arg d + 576#64 + BitVec.ofNat 64 8 = poolOf arg d + 584#64 := by
    generalize poolOf arg d = p
    bv_omega
  exact ⟨eO, eR, rfl, hx, rfl, rfl, rfl, rfl, word_self fun i hi ↦ own i (Nat.lt_of_lt_of_le hi (by decide)),
    word_self (mapped_sub (o := 8) own (Nat.le_of_ble_eq_true rfl)),
    word_self (mapped_sub (o := 32) mC (Nat.le_of_ble_eq_true rfl)),
    word_self (mapped_sub (o := 40) mC (Nat.le_of_ble_eq_true rfl)),
    word_self fun i hi ↦ mP i (Nat.lt_of_lt_of_le hi (Nat.le_of_ble_eq_true rfl)),
    wordAt_self (p584 ▸ mapped_sub (o := 8) mP (Nat.le_of_ble_eq_true rfl)),
    word_self (t24 ▸ mapped_sub (o := 8) mT (Nat.le_of_ble_eq_true rfl)),
    wordAt_self (t32 ▸ mapped_sub (o := 16) mT (Nat.le_of_ble_eq_true rfl))⟩

/-- `ThreadMeets`' two runs, for the hand by its places. -/
theorem worker_both (hpre : ∀ σ, rt.pre σ) (hC : Code k kl ks kh kr kd kv km ki kc)
    (hP : Places H t cl pool num arr e np nl nT arg m.dmem)
    (hE : ThreadEntry rt n off tb sp arg σ1 m) (hF : ReadyAt H t cl pool num arr e np nl nT n off tb sp arg σ1 m.dmem)
    (hnz : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0) :
    ThreadRun rt Pk tb H (Others rt Pk H) (WorkerDidAt H t num e n off tb sp arg m.dmem)
        ⟨⟨m, Host.addrOf (k + 0)⟩, σ1, first H n off tb sp, H.x0, fun _ ↦ False, fun _ ↦ False⟩ ∧
      ThreadRun rt Pk tb H Alone (fun c' ↦ RanAt rt H.x0 t num e n off tb sp arg σ1 m.dmem c'.rt c'.st.data.dmem)
        ⟨⟨m, Host.addrOf (k + 0)⟩, σ1, first H n off tb sp, H.x0, fun _ ↦ False, fun _ ↦ False⟩ := by
  have hT : 424 + rt.budget ≤ n := Nat.le_trans (Nat.add_comm _ _ ▸ Nat.le_max_left _ _) hE.1
  have hn : 552 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hE.1
  have naw := (hE.2.2.2.2.2.2.2.2.2.2.2.1.2.2 (arg, 24) hF.live).2.1
  obtain ⟨B, rfl⟩ : ∃ B, n = 80 + B := ⟨n - 80, by omega⟩
  obtain rfl := hP.entry
  exact ⟨(worker_run (End := fun c ↦ AtomicAt Host.exe [H.wait] c.st ∧ c.st.data.df = false ∧
      WorkerDidAt H t num (Main.entryAt arr num) (80 + B) off tb sp arg m.dmem c) hC hP hE hF hnz (by omega) (by omega)
      (ready_setting hpre hP hF fun _ _ _ h ↦ h)
      fun _ _ h hat wid itk cur ent once scr _ ↦
        .done _ ⟨hat, h.df, did_of hP hF naw h wid itk cur ent once scr⟩).run,
    (worker_run (End := fun c ↦ AtomicAt Host.exe [H.wait] c.st ∧ c.st.data.df = false ∧
      RanAt rt H.x0 t num (Main.entryAt arr num) (80 + B) off tb sp arg σ1 m.dmem c.rt c.st.data.dmem) hC hP hE hF hnz
      (by omega) (by omega)
      (ready_setting hpre hP hF fun _ _ h hi ↦ others_alone hP h hi)
      fun _ _ h hat wid itk _ ent once scr _ ↦ .done _ ⟨hat, h.df, ran_of hP hE hF h wid itk ent once scr⟩).run⟩

/-- **WHAT THE CREATOR MAY SEE OF THE COUNT WHILE THE START RUNS**: at every cut on the way to the first wait, the
others having run as the hand allows, the count of the worker's `Thread` is what they hold plus at least one of the
worker's (`Counted`). `start_drop` draws the conclusion for the creator's own drop. -/
theorem worker_counted (hpre : ∀ σ, rt.pre σ) (hC : Code k kl ks kh kr kd kv km ki kc)
    (hP : Places H t cl pool num arr e np nl nT arg m.dmem)
    (hE : ThreadEntry rt n off tb sp arg σ1 m) (hF : ReadyAt H t cl pool num arr e np nl nT n off tb sp arg σ1 m.dmem)
    (hnz : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0) :
    Counted t H.x0 m.dmem ∧ Runs rt Pk tb H (Others rt Pk H) (Counted t) (fun c ↦ AtomicAt Host.exe [H.wait] c.st)
      ⟨⟨m, Host.addrOf (k + 0)⟩, σ1, first H n off tb sp, H.x0, fun _ ↦ False, fun _ ↦ False⟩ := by
  have hT : 424 + rt.budget ≤ n := Nat.le_trans (Nat.add_comm _ _ ▸ Nat.le_max_left _ _) hE.1
  have hn : 552 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hE.1
  obtain ⟨B, rfl⟩ : ∃ B, n = 80 + B := ⟨n - 80, by omega⟩
  obtain rfl := hP.entry
  exact ⟨⟨1, Nat.le_refl _, hF.count⟩, worker_run hC hP hE hF hnz (by omega) (by omega)
    (ready_setting hpre hP hF fun _ _ _ h ↦ h) fun _ _ _ hat _ _ _ _ _ _ _ ↦ .done _ hat⟩

omit [Host] in
/-- **The creator's drop never leaves `0`**: with its one reference counted (`x = 1`), the count is at least `2` before
the drop, wherever the start is. So the flags on which the creator branches say the same as after a finished start, and
the `Thread` is not freed. -/
theorem start_drop {d : DataMem} {v : Nat} (h : Counted t 1 d) (hw : WordAt d t 8 v) : 2 ≤ v ∧ v - 1 ≠ 0 := by
  obtain ⟨r, hr, h⟩ := h
  have := h.2.symm.trans hw.2
  omega

/-- **A pool worker's start routine meets `WorkerDid`, however the others run, and `Ran`, when none runs.** `n` is the
thread's stack, `x0` the creator's references to its `Thread`: one, or none once it dropped its handle. The C library
has `__cxa_thread_atexit_impl` (`hnz`), and its calls may start from every state (`hpre`): `RuntimeFits` says so of the
real one. -/
theorem worker_meets {x0 : Nat} (hx : x0 ≤ 1) (hpre : ∀ σ, rt.pre σ) (hC : Code k kl ks kh kr kd kv km ki kc)
    (hnz : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0) :
    ThreadMeets rt Pk n off (Kraken.label! ProverX64V3Clmul.Runtime.ThreadStart.entryLabel) Nat (Ready x0 n off)
      (fun _ _ arg _ d ↦ workerHand x0 arg d) (WorkerDid x0 n off) (Ran rt x0 n off) := by
  intro tb sp arg σ m hE hF
  rw [hC.start.label (j := 0) rfl]
  exact worker_both hpre hC (hand_places hx hF (hE.2.2.2.2.2.2.2.2.2.2.2.1.2.2 (arg, 24) hF.live).2.1) hE hF hnz

end

end

end ProverAsm.Runtime.Worker
