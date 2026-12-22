module

public import ProverAsm.Witness.X64.Tramp.Fc.Free
public import ProverAsm.Witness.X64.Tramp.Fc.Copy0
public import ProverAsm.Witness.X64.FcLanes.Spec

/-!
# `from_committed`'s trampoline meets the pool's contract

`fc_jobSpec`: `Witness::from_committed`'s trampoline meets `JobSpec` for the effect `blocksEff` of
the extent's blocks with the model's values (`fromCommittedVal`), under the callees' contracts and
the contracts of the pieces it shares with `run` (`FcSliceSpec`, `FcLinearSpec`, `FcChiSpec`).
`fromCommitted_site_ok`: `drain` on the job then leaves every byte of the extent the model's
(`BufsPost`); `fromCommitted_site_placed` takes `FcLanesSpec` from the `lanes` closure's placement
(`fcLanes_spec`).

The job (`FcEnv`): the environment's words (`FcEnv.ws`), the committed column, the extent. Its
invariant (`FcEnv.Inv`) is `SiteInv` of the words, the regions the trampoline reads (`FcEnv.rs`:
the committed column, the constants) and the extent, with the constants at their labels, as
`run`'s job has it. `FcEnv.Ok` is what does not depend on memory.

A claim's run (`fc_claim`): the prologue to the task loop's head, the tasks (`task_step`, by
induction on the tasks left in `task_loop`), the return (`FcPost`). A task: the allocations, the
gather, the slice, round `0`'s copy, the round loop (`round_loop`), the frees.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (FcLanesSpec Table tableAddr TablesIn InTables)
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- What a task reaches: the head at the next task, the epilogue, or a stop entry. -/
def TaskR [Kraken.Labels] [Host] (x : Ctx) (k t : Nat) (st' : MachineState) : Prop :=
  (∃ g', At2 k x.m0 48 x.Out (Hh x) head (Ph x) g' st' ∧ (g' 25).toNat = t + 1) ∨
    (∃ g', At2 k x.m0 48 x.Out (H880 x) c880 (P880 x) g' st') ∨ AtStop st'

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A task**: from the head, its blocks' allocations, the gather, the slice, the rounds and the
frees, to the head at the next task or the epilogue, or a stop entry. -/
theorem task_step (hp : Placed code k) (hx : Ok x) (hcal : CallocSpec x.rt x.S')
    (hfs : FreeSpec x.rt x.S') (hcpy : MemcpySpec x.S') (hlanes : FcLanesSpec x.S')
    (hslice : FcSliceSpec k) (hlin : FcLinearSpec k) (hchi : FcChiSpec k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st) :
    Eventually (step1 Host.exe) (TaskR x k (g 25).toNat) st := by
  have stp : ∀ {s : MachineState}, AtStop s →
      Eventually (step1 Host.exe) (TaskR x k (g 25).toNat) s := fun h ↦ .done _ (.inr (.inr h))
  refine (head_c49 hp hx hcal hA).bind fun s1 ⟨g1, h1, e1⟩ ↦ ?_
  refine (c49_step hp hx h1).bind fun s2 h2 ↦ h2.elim (fun ⟨g2, h2, e2⟩ ↦ ?_) stp
  refine (c52_step hp hx h2).bind fun s3 h3 ↦ h3.elim (fun h3 ↦ ?_) stp
  refine (c120_step hp hx hcal h3).bind fun s4 h4 ↦ h4.elim (fun ⟨g4, h4, e4⟩ ↦ ?_) stp
  refine (c141_step hp hx hcal h4).bind fun s5 h5 ↦ h5.elim (fun ⟨g5, h5, e5⟩ ↦ ?_) stp
  refine (c147_step hp hx h5).bind fun s6 h6 ↦ h6.elim (fun ⟨g6, h6, e6⟩ ↦ ?_) stp
  refine (c150_step hx hslice h6).bind fun s7 h7 ↦ h7.elim (fun h7 ↦ ?_) stp
  refine (c653_step hp hx h7).bind fun s8 ⟨g8, h8, e8⟩ ↦ ?_
  refine (c654_step hp hx hcpy h8).bind fun s9 ⟨g9, h9, e9⟩ ↦ ?_
  refine (c694_step hp hx hlanes h9).bind fun s10 ⟨g10, h10, e10⟩ ↦ ?_
  refine (c696_step hp hx h10).bind fun s11 ⟨g11, h11, e11⟩ ↦ ?_
  refine (round_loop hp hx hlin hcpy hchi hlanes 24 g11 s11 h11 (Nat.sub_le _ _)).bind
    fun s12 h12 ↦ h12.elim (fun ⟨g12, h12, e12⟩ ↦ ?_) stp
  refine (c27_step hp hx hfs h12).bind fun s13 ⟨g13, h13, e13⟩ ↦ ?_
  refine (c35_step hp hx hfs h13).bind fun s14 ⟨g14, h14, e14⟩ ↦ ?_
  refine (c37_step hp hx hfs h14).bind fun s15 ⟨g15, h15, e15⟩ ↦ ?_
  refine (c39_step hp hx h15).mono fun s16 h16 ↦
    h16.elim (fun ⟨g16, h16, e16⟩ ↦ .inl ⟨g16, h16, ?_⟩) (fun h ↦ .inr (.inl h))
  rw [e16, e15, e14, e13, e12, e11, e10, e9, e8, e6, e5, e4, e2, e1]

/-- **The task loop**: from the head, by induction on the tasks left, the epilogue or a stop
entry. -/
theorem task_loop (hp : Placed code k) (hx : Ok x) (hcal : CallocSpec x.rt x.S')
    (hfs : FreeSpec x.rt x.S') (hcpy : MemcpySpec x.S') (hlanes : FcLanesSpec x.S')
    (hslice : FcSliceSpec k) (hlin : FcLinearSpec k) (hchi : FcChiSpec k) (n : Nat) :
    ∀ (g : Nat → BitVec 64) (st : MachineState), At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st →
      x.stop - (g 25).toNat ≤ n → Eventually (step1 Host.exe) (fun st' ↦
        (∃ g', At2 k x.m0 48 x.Out (H880 x) c880 (P880 x) g' st') ∨ AtStop st') st := by
  induction n with
  | zero =>
    intro g st hA hn
    have := hA.p.2.1.2.1
    omega
  | succ n ih =>
    intro g st hA hn
    refine (task_step hp hx hcal hfs hcpy hlanes hslice hlin hchi hA).bind fun s h ↦ ?_
    rcases h with ⟨g', h', e'⟩ | h | h
    · exact ih g' s h' (by omega)
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)

/-- **A claim's run**: from the entry, the return with `FcPost`, or a stop entry. -/
theorem fc_claim (hp : Placed code k) (hx : Ok x) (hcal : CallocSpec x.rt x.S')
    (hfs : FreeSpec x.rt x.S') (hcpy : MemcpySpec x.S') (hlanes : FcLanesSpec x.S')
    (hslice : FcSliceSpec k) (hlin : FcLinearSpec k) (hchi : FcChiSpec k) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf x.m0 ∧
      rspOf st'.data = rspOf x.m0 + 8#64 ∧ FcPost x st'.data) ∨ AtStop st')
      ⟨x.m0, Host.addrOf k⟩ :=
  (to_c10 hp hx).bind fun _ ⟨_, h1⟩ ↦ (c10_step hp hx h1).bind fun _ ⟨_, h2⟩ ↦
    (task_loop hp hx hcal hfs hcpy hlanes hslice hlin hchi x.stop _ _ h2 (Nat.sub_le _ _)).bind
      fun _ h3 ↦ h3.elim (fun ⟨_, h4⟩ ↦ (c880_exit hp hx h4).mono fun _ h ↦ .inl h)
        fun h ↦ .done _ (.inr h)

end

/-! ## The job -/

/-- **`from_committed`'s job**: the environment's words, the committed column, the extent. -/
structure FcEnv where
  data : BitVec 64
  c : BitVec 64
  np : BitVec 64
  dp : BitVec 64
  sl : BitVec 64
  cm : BitVec 64
  len : Nat
  n : Nat
  depth : Nat
  ext : BitVec 64
  written : Nat
  cap : BitVec 64
  arr : BitVec 64

namespace FcEnv

variable (e : FcEnv)

/-- The environment's words. -/
def ws : List (BitVec 64 × Nat) :=
  fromCommittedWords e.data e.c e.np e.dp e.sl e.cm e.len e.n e.depth e.ext e.written e.cap e.arr

/-- The extent's bytes. -/
def extSize : Nat := 8 * (25 * (12800 * e.written))

section
variable [Kraken.Labels]

/-- The regions the trampoline reads: the committed column, the constants. -/
def rs : List (BitVec 64 × Nat) :=
  [(e.cm, 200 * e.n)] ++ fcRdTables.map fun t ↦ (tableAddr t, t.2.1.length)

end

/-- The buffer it writes: the extent. -/
def bufs : List Buf := [extBuf e.ext e.written]

section
variable [Kraken.Labels]

/-- **The job's invariant**: `SiteInv`, the constants at their labels. -/
def Inv (d : DataMem) : Prop := SiteInv e.ws e.rs e.bufs d ∧ TablesIn d fcRdTables

/-- The job's bytes. -/
def J : BitVec 64 → Prop := SiteJ e.ws e.rs e.bufs

end

/-- The claims' effect: the extent's blocks, the model's values of the committed column. -/
def eff : Claim → DataMem → DataMem :=
  blocksEff (bufsRanges e.bufs) (decodeCommitted e.cm (25 * e.n))
    (fromCommittedVal e.n e.written e.ext)

section
variable [Kraken.Labels]

/-- **What does not depend on memory**: the stacks, the regions not wrapping and apart. -/
structure Ok (S S' : Nat) : Prop where
  big : S' + 1500 ≤ S
  linStack : ProverAsm.Statement.Keccak.linearStack ≤ S'
  lanesStack : 680 ≤ S'
  noWrap : ∀ q ∈ e.ws, NoWrap q.1 8
  closure : NoWrap e.c 40
  slNoWrap : NoWrap e.sl 24
  extNoWrap : NoWrap e.ext e.extSize
  lenLe : 25 * e.n ≤ e.len
  blocks : 512 * e.written ≤ e.n
  colNoWrap : e.cm.toNat + 200 * e.n ≤ 2 ^ 64
  colExt : Apart e.cm (200 * e.n) e.ext e.extSize
  slotNoWrap : ∀ t < e.written, NoWrap (e.arr + BitVec.ofNat 64 (16 * t)) 16
  tabExt : ∀ p, InTables fcRdTables p → ¬ InRange e.ext e.extSize p

end

/-- **A claim of the job**, as the cut proof's `Ctx`. -/
def ctx (m : MachineData) (rt : Runtime) (S S' T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (cl : Claim) : Ctx where
  m0 := m
  rt := rt
  S := S
  S' := S'
  T := T
  tbs := tbs
  off := off
  σ0 := σ
  lines := lines
  start := cl.start
  stop := cl.stop
  data := e.data
  c := e.c
  np := e.np
  dp := e.dp
  sl := e.sl
  cm := e.cm
  len := e.len
  n := e.n
  depth := e.depth
  ext := e.ext
  written := e.written
  cap := e.cap
  arr := e.arr

end FcEnv

section
variable [Host] {k : Nat} {e : FcEnv} {S S' : Nat}

/-- **A claim's `Ok`**, from the job's facts and the claim's precondition. -/
theorem FcEnv.ok (he : e.Ok S S') {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {vt cell : BitVec 64} {cl : Claim} (hcl : ClaimOf T e.written cl) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {m : MachineData}
    (hpre : ClaimPre S (forEachJob fromCommittedTrampoline e.data vt e.written) cell e.Inv e.J
      (fun _ _ ↦ True) cl m)
    (hrt : RtAt rt σ m.dmem) (hts : TlsScratch σ T tbs off lines m.dmem)
    (hoff : ∀ p, e.J p ∨ scratchRet m S p → OffRt σ T tbs off lines p) :
    _root_.ProverAsm.Witness.X64.Tramp.Fc.Ok (e.ctx m rt S S' T tbs off σ lines cl) := by
  obtain ⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, ⟨hsi, htab⟩, -, hdf⟩ := hpre
  have hextJ : ∀ p, InRange e.ext e.extSize p → e.J p := fun p h ↦
    .inl ⟨_, List.mem_singleton_self _, h⟩
  have hwJ : ∀ q ∈ e.ws, ∀ i < 8, e.J (q.1 + BitVec.ofNat 64 i) := fun q hq i hi ↦
    .inr (.inl ⟨q, hq, Run.inRange_add hi⟩)
  have hrJ : ∀ r ∈ e.rs, ∀ p, InRange r.1 r.2 p → e.J p := fun r hr p h ↦ .inr (.inr ⟨r, hr, h⟩)
  have hcol : (e.cm, 200 * e.n) ∈ e.rs := by simp [FcEnv.rs]
  have htabR : ∀ t ∈ fcRdTables, (tableAddr t, t.2.1.length) ∈ e.rs := fun t ht ↦
    List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  exact
    { rdi := hrdi, rsi := hrsi, rdx := hrdx, claim := hcl.1, inside := hcl.2.1, stack := hst,
      align := hal, big := he.big, words := hsi.words, noWrap := he.noWrap,
      wordsOff := fun q hq i hi h ↦ hJ _ h (hwJ q hq i hi), closure := he.closure,
      slNoWrap := he.slNoWrap, rtAt := hrt, tls := hts,
      offWords := fun q hq i hi ↦ hoff _ (.inl (hwJ q hq i hi)),
      offStack := fun p h ↦ hoff p (.inr h), df := hdf, extNoWrap := he.extNoWrap,
      extMapped := hsi.bufs _ (List.mem_singleton_self _),
      extOff := fun p h ↦ ⟨fun hs ↦ hJ p hs (hextJ p h), hoff p (.inl (hextJ p h))⟩,
      wordsExt := fun q hq i hi h ↦ hsi.apart q hq _ (List.mem_singleton_self _) i hi h,
      lenLe := he.lenLe, blocks := he.blocks, colNoWrap := he.colNoWrap,
      colMapped := hsi.reads _ hcol,
      colOff := fun p h ↦ ⟨fun hs ↦ hJ p hs (hrJ _ hcol p h), hoff p (.inl (hrJ _ hcol p h))⟩,
      colExt := he.colExt, slotNoWrap := he.slotNoWrap, tables := htab,
      tabOff := fun p ⟨t, ht, h⟩ ↦ ⟨fun hs ↦ hJ p hs (hrJ _ (htabR t ht) p h),
        hoff p (.inl (hrJ _ (htabR t ht) p h)), he.tabExt p ⟨t, ht, h⟩⟩,
      linStack := he.linStack, lanesStack := he.lanesStack }

omit [Host] in
/-- **Block `t` of the extent, word by word**: if each of block `t`'s words of every round holds
`f`, every byte of block `t`'s ranges of the extent is `wordByte` of `f`. -/
theorem extBlock_bytes {d : DataMem} {ext : BitVec 64} {w t : Nat} {f : Nat → UInt64}
    (hw : ext.toNat + 8 * (25 * (12800 * w)) ≤ 2 ^ 64) (ht : t < w)
    (h : ∀ r < 25, ∀ k < 12800, WordAt d (ext + BitVec.ofNat 64 (8 * ((r * w + t) * 12800 + k))) 8
      (f ((r * w + t) * 12800 + k)).toNat)
    {p : BitVec 64} (hp : InRanges ((extBuf ext w).ranges t) p) :
    d.get? p = some (wordByte ext f p) := by
  simp only [Buf.ranges, extBuf, ht, ↓reduceIte] at hp
  obtain ⟨a, ha, k, hk, he⟩ := (inRanges_stride rfl ht hw).1 hp
  have e2 : a * (12800 * w) + 12800 * t = (a * w + t) * 12800 := by
    rw [Nat.mul_comm 12800 w, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm t]
  rw [e2] at he
  have hle := slot_le ht ha
  have hx : p = ext + BitVec.ofNat 64 (8 * ((a * w + t) * 12800 + k / 8)) +
      BitVec.ofNat 64 (k % 8) := by
    have h1 := BitVec.toNat_sub p ext
    rw [he] at h1
    have hpl := p.isLt
    have hcl := ext.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [hx, WordAt.byte (h a ha (k / 8) (by omega)) (by omega)]
  unfold wordByte
  congr 1
  have hoff : (ext + BitVec.ofNat 64 (8 * ((a * w + t) * 12800 + k / 8)) +
      BitVec.ofNat 64 (k % 8) - ext).toNat = 8 * ((a * w + t) * 12800 + k / 8) + k % 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact toNat_add_ofNat_sub (by omega)
  rw [hoff, show (8 * ((a * w + t) * 12800 + k / 8) + k % 8) / 8 =
    (a * w + t) * 12800 + k / 8 by omega,
    show (8 * ((a * w + t) * 12800 + k / 8) + k % 8) % 8 = k % 8 by omega, ProverAsm.Runtime.byteOf,
    UInt64.toNat_toBitVec]

/-- **`from_committed`'s trampoline meets the pool's contract.** -/
theorem fc_jobSpec (hp : Placed code k) (he : e.Ok S S') {rt : Runtime} (hcs : CallocSpec rt S')
    (hfs : FreeSpec rt S') (hmc : MemcpySpec S') (hls : FcLanesSpec S') (hslice : FcSliceSpec k)
    (hlin : FcLinearSpec k) (hchi : FcChiSpec k) {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {vt cell : BitVec 64} {H : BitVec 64 → Prop} :
    JobSpec rt S T tbs off (forEachJob fromCommittedTrampoline e.data vt e.written) cell e.Inv e.J
      (fun _ _ ↦ True) e.eff (sameOff H) (fun _ ↦ []) := by
  rintro cl hcl σ lines m ⟨hpre, -, hrt, hts, hoff⟩
  let x := e.ctx m rt S S' T tbs off σ lines cl
  have hx : Ok x := FcEnv.ok he hcl hpre hrt hts hoff
  have hentry : (forEachJob fromCommittedTrampoline e.data vt e.written).entry =
      Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  refine (fc_claim (x := x) hp hx hcs hfs hmc hls hslice hlin hchi).mono fun st' h ↦
    h.imp (fun h ↦ ?_) id
  obtain ⟨hpc, hsp, hsv, hdf, ⟨σ', hrtσ, htls, hlive, hown, -⟩, hext, hso⟩ := h
  simp only [List.nil_append] at hlive
  have hok : RangesOk (bufsRanges e.bufs) := fun g r hr ↦ by
    obtain ⟨b, hb, hr⟩ := List.mem_flatMap.1 hr
    simp only [FcEnv.bufs, List.mem_singleton] at hb
    subst hb
    unfold Buf.ranges at hr
    split at hr
    · exact strideRanges_ok _ _ _ _ _ (by decide : 8 * 12800 ≤ 2 ^ 64) r hr
    · simp at hr
  have hnoNew : ∀ p, ¬ NewLive σ σ' T lines lines p := fun p ⟨b, hb, hnew, hnl, _⟩ ↦ by
    rw [hlive] at hb
    rcases hnew with h | ⟨i, hi, he'⟩
    · exact h hb
    · exact hnl i hi he'
  refine ⟨hpc, hsp, σ', lines, ⟨⟨e.eff cl m.dmem, fun _ _ ↦ rfl, fun p hp ↦ ?_⟩, hsv, hdf⟩,
    ⟨hrtσ, htls, fun i hi p hp ↦ .inr (.inr ⟨i, hi, hp⟩), fun b hb _ ↦ by rw [hlive]; exact hb,
      fun p hp ↦ (hown p hp).elim .inl fun h ↦ .inr (.inl h)⟩, fun _ h ↦ by cases h⟩
  rw [FcEnv.eff, get?_blocksEff hok]
  split
  · -- a byte of the claim's blocks: the model's
    rename_i hw
    obtain ⟨t, htm, hin⟩ := hw
    rw [List.mem_range'_1] at htm
    obtain ⟨b, hb, hin⟩ := inRanges_bufs.mp hin
    simp only [FcEnv.bufs, List.mem_singleton] at hb
    subst hb
    have h1 := hcl.1
    have h2 : cl.stop ≤ e.written := hcl.2.1
    have ht : t < e.written := by omega
    rw [extBlock_bytes (f := fcVal x) he.extNoWrap ht
      (fun r hr k hk ↦ hext t htm.1 (show t < cl.stop by omega) r hr k hk) hin]
    rfl
  · -- elsewhere: as at the claim's start, outside the scratch stack and the runtime's memory
    rename_i hw
    refine hso p fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hp (.inl h)
    · obtain ⟨t, h1, h2, h3⟩ := h
      have h2' : t < cl.stop := h2
      have h1' : cl.start ≤ t := h1
      exact hw ⟨t, List.mem_range'_1.mpr ⟨h1', by omega⟩,
        inRanges_bufs.mpr ⟨_, List.mem_singleton_self _, h3⟩⟩
    · exact hp (.inr ⟨.inl h, hnoNew p⟩)
    · exact hp (.inr ⟨.inr (.inl h), hnoNew p⟩)

/-- **`FcJobTarget`**, `from_committed`'s trampoline's contract, for the job's words, read regions
and constants. -/
theorem fc_jobTarget (hp : Placed code k) (he : e.Ok S S') {rt : Runtime} (hcs : CallocSpec rt S')
    (hfs : FreeSpec rt S') (hmc : MemcpySpec S') (hls : FcLanesSpec S') (hslice : FcSliceSpec k)
    (hlin : FcLinearSpec k) (hchi : FcChiSpec k) {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {vt cell : BitVec 64} {H : BitVec 64 → Prop} :
    FcJobTarget rt S T tbs off e.data vt cell e.ws e.rs fcRdTables e.ext e.written e.cm e.n H :=
  fc_jobSpec hp he hcs hfs hmc hls hslice hlin hchi

/-- **`from_committed`'s dispatch on the machine**: `drain` on the job leaves every byte of the
extent the model's, outside the scratch stack, the counter and the heap's scratch `H`. -/
theorem fromCommitted_site_ok (hp : Placed code k) (he : e.Ok S S') {rt : Runtime} {off : Nat}
    {cell : BitVec 64} (hd : DrainSpecRaceFree rt S cell off) (hcs : CallocSpec rt S')
    (hfs : FreeSpec rt S') (hmc : MemcpySpec S') (hls : FcLanesSpec S') (hslice : FcSliceSpec k)
    (hlin : FcLinearSpec k) (hchi : FcChiSpec k) {σ : RtState} {T : Nat}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {vt : BitVec 64} {w0 : Nat}
    (hcell : ∀ i < 8, ¬ InRange e.ext e.extSize (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ InRange e.cm (8 * (25 * e.n)) (cell + BitVec.ofNat 64 i))
    {H : BitVec 64 → Prop} (hH : ∀ p, InRange e.cm (8 * (25 * e.n)) p → ¬ H p)
    (hHw : ∀ w ∈ e.ws, ∀ i < 8, ¬ H (w.1 + BitVec.ofNat 64 i))
    (hHr : ∀ r ∈ e.rs, ∀ i < r.2, ¬ H (r.1 + BitVec.ofNat 64 i))
    (hHb : ∀ i < e.extSize, ¬ H (e.ext + BitVec.ofNat 64 i)) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (forEachJob fromCommittedTrampoline e.data vt e.written) cell 0 w0 m ∧
        e.Inv m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, e.J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ e.J p)
      (BufsPost e.bufs (decodeCommitted e.cm (25 * e.n)) (fromCommittedVal e.n e.written e.ext) S H
        σ T lines) := by
  have hb : BufsOk e.bufs :=
    ⟨fun b hb ↦ by
        simp only [FcEnv.bufs, List.mem_singleton] at hb; subst hb; exact he.extNoWrap,
      fun b hb ↦ by
        simp only [FcEnv.bufs, List.mem_singleton] at hb; subst hb
        exact (by decide : 0 < 12800),
      fun b hb ↦ by
        simp only [FcEnv.bufs, List.mem_singleton] at hb; subst hb
        exact (by decide : 8 * 12800 ≤ 2 ^ 64),
      fun b hb b' hb' hne ↦ by
        simp only [FcEnv.bufs, List.mem_singleton] at hb hb'; subst hb hb'; exact absurd rfl hne⟩
  have hextIn : ∀ c' p, blocksW (bufsRanges e.bufs) c' p → InRange e.ext e.extSize p :=
    fun c' p ⟨g, _, hg⟩ ↦ by
      obtain ⟨b, hb', h⟩ := inRanges_bufs.mp hg
      have := b.inRange_of (hb.noWrap b hb') h
      simp only [FcEnv.bufs, List.mem_singleton] at hb'
      subst hb'
      exact this
  refine bufs_site hd hb (fun b hb' p h hin ↦ ?_) (decodeCommitted_congr e.cm (by
      have := he.colNoWrap; omega))
    (fun b hb' i hi h ↦ ?_) hcellR hH
    (fun b hb' ↦ by simp only [FcEnv.bufs, List.mem_singleton] at hb'; subst hb'; exact Nat.le_refl _)
    (fun d d' ⟨hsi, htab⟩ hk hs ↦ ⟨siteInv_frame hb d d' hsi hk hs,
      fun t ht ↦ ⟨fun i hi ↦ by
        rw [hs _ fun ⟨c', hc'⟩ ↦ he.tabExt _ ⟨t, ht, Run.inRange_add hi⟩ (hextIn c' _ hc')]
        exact (htab t ht).1 i hi, (htab t ht).2⟩⟩)
    (fun d d' hsame ⟨hsi, htab⟩ ↦ ⟨siteInv_sameOff hHw hHr (fun b hb' i hi ↦ by
        simp only [FcEnv.bufs, List.mem_singleton] at hb'; subst hb'
        exact hHb i hi) d d' hsame hsi,
      fun t ht ↦ ⟨fun i hi ↦ by
        rw [← hsame _ (hHr _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) i
          (by simpa using hi))]
        exact (htab t ht).1 i hi, (htab t ht).2⟩⟩)
    (fc_jobSpec hp he hcs hfs hmc hls hslice hlin hchi)
  · simp only [FcEnv.bufs, List.mem_singleton] at hb'
    subst hb'
    rw [show 8 * (25 * e.n) = 200 * e.n by omega] at hin
    exact not_both he.colExt he.colNoWrap he.extNoWrap hin h
  · simp only [FcEnv.bufs, List.mem_singleton] at hb'
    subst hb'
    exact hcell i hi h


/-- **`from_committed`'s dispatch, the `lanes` closure placed**: `fromCommitted_site_ok` with
`FcLanesSpec` from the closure's placement at `kL` (`fcLanes_spec`, its `680` bytes of stack
`FcEnv.Ok`'s). -/
theorem fromCommitted_site_placed (hp : Placed code k) {kL : Nat}
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure12.code kL) (he : e.Ok S S')
    {rt : Runtime} {off : Nat} {cell : BitVec 64} (hd : DrainSpecRaceFree rt S cell off)
    (hcs : CallocSpec rt S') (hfs : FreeSpec rt S') (hmc : MemcpySpec S')
    (hslice : FcSliceSpec k) (hlin : FcLinearSpec k) (hchi : FcChiSpec k) {σ : RtState} {T : Nat}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {vt : BitVec 64} {w0 : Nat}
    (hcell : ∀ i < 8, ¬ InRange e.ext e.extSize (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ InRange e.cm (8 * (25 * e.n)) (cell + BitVec.ofNat 64 i))
    {H : BitVec 64 → Prop} (hH : ∀ p, InRange e.cm (8 * (25 * e.n)) p → ¬ H p)
    (hHw : ∀ w ∈ e.ws, ∀ i < 8, ¬ H (w.1 + BitVec.ofNat 64 i))
    (hHr : ∀ r ∈ e.rs, ∀ i < r.2, ¬ H (r.1 + BitVec.ofNat 64 i))
    (hHb : ∀ i < e.extSize, ¬ H (e.ext + BitVec.ofNat 64 i)) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (forEachJob fromCommittedTrampoline e.data vt e.written) cell 0 w0 m ∧
        e.Inv m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, e.J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ e.J p)
      (BufsPost e.bufs (decodeCommitted e.cm (25 * e.n)) (fromCommittedVal e.n e.written e.ext) S H
        σ T lines) :=
  fromCommitted_site_ok (vt := vt) (w0 := w0) hp he hd hcs hfs hmc
    (ProverAsm.Witness.X64.FcLanes.fcLanes_spec hpL he.lanesStack) hslice hlin hchi hcell hcellR hH
    hHw hHr hHb

end

end

end ProverAsm.Witness.X64.Tramp.Fc
