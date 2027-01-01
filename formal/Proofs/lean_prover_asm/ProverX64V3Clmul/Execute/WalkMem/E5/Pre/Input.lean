module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Reads
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.InputWalks
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Get
public import ProverX64V3Clmul.Execute.SegWalk.Handler
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): `keccak_input`

From the reads done (4151, `ReadLoop … 17`), the handler calls
`keccak_input(464(%rsp), flags, 144(%rsp))` (`SegWalk.KeccakInputSpec`; the flags' word `inFlagsS`
carries `in_odd` and `val`, `FlagsArg`), with the 17 reads' low limbs at `144(%rsp)`. Its result:

- `Err` (the model's `keccakInputOf` none): `{closure#20}` (`SegWalk.KeccakFaultSpec`) builds the
  error of the cell at the `Err`'s index, which the handler copies to the result and the error
  exit; `OpPost`'s error branch (`runOp_keccak_input_error`);
- `Ok` of the lanes: copied to `464(%rsp)` and `752(%rsp)`, on to `grow_one` (4214, the
  `Vec<Lanes>` full) or the push (4217): `InputDone`.

`input_ok` is the step; the call itself is the loop's state after a call that writes only frame
bytes (`On.of_frameCall`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Pre

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load wordAt_of_write)
open ProverX64V3Clmul.Execute.WalkMem.E5 (readsAll keccakReads_all runOp_keccak_input_error
  keccakCellAt_ok)
open ProverX64V3Clmul.Execute.SegWalk (KeccakInputSpec KeccakFaultSpec FlagsArg LimbsAt OutOk
  NewErrAt errBytes inputBytes keccakFaultBytes SitesOffStack)
open ProverX64V3Clmul.Execute.SegRun (ErrAt)
open ProverAsm.Model.Execute (Op maxCells keccakOffsets Mem keccakReads keccakInputOf)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakFlags KeccakState)

@[expose] public section

/-! ## The values -/

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
/-- **The flags' word's low half** is the flags' word at `1416(%rsp)`. -/
theorem flags_low {fw b1 b2 pbv : Nat} (hfw : fw < 2 ^ 32) (hb1 : b1 < 256) :
    ((BitVec.ofNat 64 pbv <<< 48 ||| ((BitVec.ofNat 64 b2 <<< 40) |||
      (BitVec.ofNat 64 fw + BitVec.ofNat 64 b1 <<< 32))).toNat % 2 ^ 32 = fw) := by
  have e1 : (BitVec.ofNat 64 fw + BitVec.ofNat 64 b1 <<< 32).toNat = fw + b1 * 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_or, BitVec.toNat_or, Nat.or_mod_two_pow, Nat.or_mod_two_pow, e1,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have z1 : BitVec.toNat (BitVec.ofNat 64 pbv) * 2 ^ 48 % 2 ^ 64 % 2 ^ 32 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by decide)) _)
  have z2 : BitVec.toNat (BitVec.ofNat 64 b2) * 2 ^ 40 % 2 ^ 64 % 2 ^ 32 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by decide)) _)
  rw [z1, z2, Nat.zero_or, Nat.zero_or]
  omega

/-- **The flags' argument** (`inFlagsS`): `in_odd` its byte `0`, `val` its byte `2`. -/
theorem inFlags_arg {f : KeccakFlags} {b1 b2 pbv : Nat}
    (h1424 : env.load 0 1424 8 = BitVec.ofNat 64 (flagsW f))
    (h1352 : env.load 0 1352 1 = BitVec.ofNat 64 b1) (hb1 : b1 < 256)
    (h1356 : env.load 0 1356 1 = BitVec.ofNat 64 b2) (hb2 : b2 < 256)
    (h1304 : env.load 0 1304 8 = BitVec.ofNat 64 pbv) :
    FlagsArg (inFlagsS.eval env) f := by
  have hfw : flagsW f < 2 ^ 32 := by
    unfold flagsW
    have := toNat_le_one f.odd; have := toNat_le_one f.outOdd
    have := toNat_le_one f.val; have := toNat_le_one f.state
    omega
  have e : (inFlagsS.eval env).toNat % 2 ^ 32 = flagsW f := by
    have ez : ∀ {o b : Nat}, env.load 0 o 1 = BitVec.ofNat 64 b → b < 256 →
        (Sym.un (.zext .W8) .W32 (.load 0 o 1)).eval env = BitVec.ofNat 64 b := fun {o b} h hb ↦ by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply (.zext .W8) .W32 (env.load 0 o 1)).toNat = _
      rw [h]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    show (BinOp.apply .or .W64 (BinOp.apply .shl .W64 (env.load 0 1304 8) (BitVec.ofNat 64 48))
      (BinOp.apply .or .W64 (BinOp.apply .shl .W64 ((Sym.un (.zext .W8) .W32 (.load 0 1356 1)).eval env)
        (BitVec.ofNat 64 40)) (BinOp.apply .add .W64 (env.load 0 1424 8)
          (BinOp.apply .shl .W64 ((Sym.un (.zext .W8) .W32 (.load 0 1352 1)).eval env)
            (BitVec.ofNat 64 32))))).toNat % 2 ^ 32 = _
    rw [ez h1356 hb2, ez h1352 hb1, h1424, h1304]
    simp only [BinOp.apply, low_W64, ext_W64, shiftCount, shiftMask]
    exact flags_low hfw hb1
  have hodd : f.odd.toNat ≤ 1 := toNat_le_one _
  have hoo : f.outOdd.toNat ≤ 1 := toNat_le_one _
  have hval : f.val.toNat ≤ 1 := toNat_le_one _
  have hst : f.state.toNat ≤ 1 := toNat_le_one _
  unfold flagsW at e
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_setWidth]
    omega
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

/-- A 64-bit equality test of two values below `2^64`. -/
theorem eq64_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval env = decide (x = y) := by
  show CmpOp.apply .eq .W64 (a.eval env) (b.eval env) = _
  rw [ha, hb]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · intro h; rw [h]

/-- A 32-bit equality test of a value below `2^32` with `1`. -/
theorem eq32_one_eval {a : Sym} {x : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (SBool.cmp .eq .W32 a (.lit 1)).eval env = decide (x = 1) := by
  show CmpOp.apply .eq .W32 (a.eval env) (BitVec.ofNat 64 1) = _
  rw [ha]
  simp only [CmpOp.apply, low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · intro h; rw [h]

end

/-! ## The state after `keccak_input` -/

/-- The 17 reads' words' low limbs, `keccak_input`'s argument. -/
def readLimbs (x : Mem GPow) (offs : List Nat) (fp : Nat) : List (LeanVM.Parameters.K × LeanVM.Parameters.K) :=
  (readsAll x (kcells offs fp)).1.map fun p ↦ (p.1.c0, p.1.c1)

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- **After `keccak_input`'s `Ok`** (4214 or 4217), the op entered at `m0` in `s0`: the loop at
`s`, a step from `s0`, the fixed locals kept, the run, the Keccak states, the rows and the lanes
as at the entry; the iteration's words, the entry's slots, `out`, the placed byte; the `Mem` after
the 17 reads, which pass (`keccakReads`), and whose low limbs make the lanes `lanes`
(`keccakInputOf`); the lanes at `464(%rsp)` and `752(%rsp)`; the counts' bound; RBX the
`Vec<Lanes>`'s length, RAX its address; the row's counts' slots (`2208 + 4 i`) the reads' counts
(`rcOf`), then zeros. -/
structure InputDone (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (offs : List Nat)
    (f : KeccakFlags) (pb out : Nat) (lanes : KeccakState) (s : LS) (m : MachineData) : Prop where
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsSlots c m0 m
  same : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk
  words : ∀ w ∈ kWords c s0, WordAt m.dmem (c.slot w.1) w.2.1 w.2.2
  ent : EntSlots c offs f pb m.dmem
  out : WordAt m.dmem (c.slot 2080) 8 out
  pb : WordAt m.dmem (c.slot 1296) 8 pb
  reads : keccakReads s0.mem (kcells offs s0.r.fp) = .ok (readLimbs s0.mem offs s0.r.fp, s.mem)
  input : keccakInputOf f (readLimbs s0.mem offs s0.r.fp) = some lanes
  at464 : ∀ i (h : i < 25), WordAt m.dmem (c.slot (464 + 8 * i)) 8 lanes[i].toNat
  at752 : ∀ i (h : i < 25), WordAt m.dmem (c.slot (752 + 8 * i)) 8 lanes[i].toNat
  bound : s.mem.CountsLe ∧ s.mem.counts ≤ 30 * s0.r.steps + 17 ∧
    s0.r.steps < ProverAsm.Model.Execute.maxSteps
  inr : ∀ i < 17, cellOf offs s0.r.fp i < maxCells
  rbx : reg m .rbx = BitVec.ofNat 64 s0.ks.size
  rax : reg m .rax = c.la
  fill : WordAt m.dmem (c.slot 2072) 8
    (ProverAsm.Model.Execute.keccakFill f (readLimbs s0.mem offs s0.r.fp)).lane.toNat
  cn : ∀ i < 30, WordAt m.dmem (c.slot (2208 + 4 * i)) 4 ((rcOf s0.mem offs s0.r.fp).getD i 0)

/-! ## Frame bookkeeping -/

omit [Host] in
/-- A slot outside another's bytes. -/
theorem slot_off_slot (hnw : NoWrap (c.R - 8#64) frameBytes) {o n o' n' : Nat}
    (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n) (hle' : o' + 8 + n' ≤ frameBytes) (hn' : 0 < n')
    (hd : o + n ≤ o' ∨ o' + n' ≤ o) {p : BitVec 64} (hp : InRange (c.slot o) n p) :
    ¬ InRange (c.slot o') n' p := fun hq ↦ by
  have h1 := slot_range hnw hle hn hp
  have h2 := slot_range hnw hle' hn' hq
  omega

/-- A word of the `Vec<Lanes>`'s header, as a walk's load from region `4`. -/
theorem la_load {m : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {o n v : Nat} (h : WordAt m.dmem (c.la + BitVec.ofNat 64 o) n v) :
    (c.env m ex ro ret).load 4 o n = BitVec.ofNat 64 v :=
  E1.load_of_wordAt (by
    rw [Env.base_eq (c.env_base_fixed m ex ro ret (j := 4) (r := (c.la, 24)) rfl)]; exact h)

/-- **A frame slot a call writes**, its bytes spilled through `frameFree`: frame bytes, none that
`Held` reads, none of the fixed locals. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.slot_spill {s : LS} {m : MachineData}
    (h : On c s L m) {o n : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    (hff : frameFree true [] [(0, o + 8, o + 8 + n)] = true) {p : BitVec 64}
    (hp : InRange (c.slot o) n p) :
    InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := by
  have hnw := h.frame_noWrap
  have hl := limW_of_slot (env := c.env m [] [] 0) rfl hnw hle hn hp
  have hok := (h.spills_ok (ex := []) (ret := 0) hff p hl).1
  refine ⟨?_, hok.2⟩
  obtain ⟨h1, h2⟩ := slot_range hnw hle hn hp
  have hnw' := hnw
  unfold NoWrap at hnw'
  rw [inRange_iff hnw']
  omega

/-- `call_leaf`, its pre- and postcondition read off the contract (a
postcondition with a `match` defeats `call_leaf`'s higher-order unification). -/
theorem call_leafQ {env : Env} {l : Label} {i : Nat} {st : MachineState}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {R : MachineState → Prop}
    (hpc : Stop.Ok env k st (.call l i)) (hspec : Spec (Kraken.label! l) P Q)
    (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Q st.data st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  call_leaf (Q := Q) hpc hspec hP cont

/-! ## `keccak_input` -/

/-- **At the call of `keccak_input`** (4164): the memory `d` of the reads' end, RSI the flags, the reads' low limbs at `144(%rsp)`. -/
def InAt (c : Ctx) (k : Nat) (fl : KeccakFlags) (limbs : List (LeanVM.Parameters.K × LeanVM.Parameters.K)) (d : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4164) ∧ st.data.dmem = d ∧ FlagsArg (reg st.data .rsi) fl ∧ LimbsAt st.data.dmem (c.slot 144) limbs

/-- **`keccak_input`** (4151, `ReadLoop … 17`, over its call at 4164, `InAt`): its `Err`, `{closure#20}` and the error exit
(`OpPost`'s error branch); its `Ok`, on to 4217 (the `Vec<Lanes>` with room) or 4214 (full) at
`InputDone`; or a stop. -/
theorem input_ok (hpl : Placed ExecuteMem.code k) (hIn : KeccakInputSpec c.rt c.S)
    (hF : KeccakFaultSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags} {pb : Nat}
    {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) {s : LS} {st : MachineState}
    (hL : ReadLoop c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out 17 s st.data)
    (hpc : st.pc = Host.addrOf (k + 4151)) {R : MachineState → Prop}
    (herr : ∀ st', OpPost c k s0 L (.keccak mo tail b8 cap out xs fl) m0 st' →
      keccakInputOf fl (readLimbs s0.mem (keccakOffsets mo tail b8 cap out xs) s0.r.fp) = none → R st')
    (hgo : ∀ (st' : MachineState) (s' : LS) (lanes : KeccakState),
      (st'.pc = Host.addrOf (k + 4217) ∧ s0.ks.size ≠ s0.hk.cap.toNat ∨
        st'.pc = Host.addrOf (k + 4214) ∧ s0.ks.size = s0.hk.cap.toNat) →
      InputDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s' st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) (fun b ↦ InAt c k fl (readLimbs s0.mem (keccakOffsets mo tail b8 cap out xs) s0.r.fp) st.data.dmem b ∧
      Eventually (step1 Host.exe) R b) st := by
  set offs := keccakOffsets mo tail b8 cap out xs with hoffs
  have hon := hL.on
  have hnw := hon.frame_noWrap
  have hF2 : frameBytes = 2696 := rfl
  have htake : (kcells offs s0.r.fp).take 17 = kcells offs s0.r.fp :=
    List.take_of_length_le (by rw [kcells_length])
  have hrl : (readsAll s0.mem (kcells offs s0.r.fp)).1.length = 17 := by
    have := reads_length s0.mem offs s0.r.fp (le_refl 17); rwa [htake] at this
  have hmem : s.mem = (readsAll s0.mem (kcells offs s0.r.fp)).2 := by rw [hL.mem, htake]
  have htop : ∀ p ∈ (readsAll s0.mem (kcells offs s0.r.fp)).1, p.1.c2 = 0 := by
    have := hL.top; rwa [htake] at this
  have hreads : keccakReads s0.mem (kcells offs s0.r.fp) =
      .ok (readLimbs s0.mem offs s0.r.fp, s.mem) := by
    rw [hmem]; exact keccakReads_all s0.mem _ htop
  have hok : ∀ i < 17, E5.keccakCellAt offs s0.r.fp i = .ok (cellOf offs s0.r.fp i) := fun i hi ↦
    keccakCellAt_ok (cellParts_eq offs i) (hL.inr i hi)
  -- The call's walk (4151).
  set env := c.env st.data [] [] (Host.addrOf (k + 4165)).toBitVec with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf : env.WFRo := hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env sNone st.data := hon.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (eval_ptr hb0 (o + 8)).trans (slot_eq c o)
  obtain ⟨hww1, hff1, hrsp1, hrdi1, hrdx1, hrsi1⟩ := in_leaf
  have hent := hL.ent
  have hfe : FlagsArg (inFlagsS.eval env) fl := by
    have w44 := wordAt_low (n := 1) (m := 3) hent.w1344
    have w48 := wordAt_low (n := 1) (m := 3) hent.w1348
    exact inFlags_arg (slot_load (o := 1416) hent.flags) (slot_load (o := 1344) w44)
      (Nat.mod_lt _ (by decide)) (slot_load (o := 1348) w48) (Nat.mod_lt _ (by decide))
      (slot_load (o := 1296) hL.pb)
  have hlimbs0 : LimbsAt st.data.dmem (c.slot 144) (readLimbs s0.mem offs s0.r.fp) := by
    intro cc hc
    have hc' : cc < (readsAll s0.mem (kcells offs s0.r.fp)).1.length := by
      simpa [readLimbs] using hc
    have hg : (readsAll s0.mem ((kcells offs s0.r.fp).take 17)).1[cc]? =
        some ((readsAll s0.mem (kcells offs s0.r.fp)).1[cc]) := by
      rw [htake]; exact List.getElem?_eq_getElem hc'
    have hcc : cc < 17 := by omega
    rw [slot_off, slot_off]
    simp only [readLimbs, List.getElem_map]
    exact ⟨hL.lo cc _ hg,
      by rw [show 144 + (16 * cc + 8) = 152 + 16 * cc by omega]
         exact hL.hi cc _ hg⟩
  obtain ⟨Sc, hwc, hwk, hmc, hsic⟩ := in_cut
  refine walk_then hpl hwc hwf ⟨trivial, trivial⟩ hpc hm ⟨fun b ⟨hmb, _, hpcb⟩ ↦ .done _ ⟨?_, ?_⟩, trivial⟩
  · have hd : b.data.dmem = st.data.dmem := hmb.dmem_eq_ro hwf hmc
    exact ⟨hpcb, hd, by rw [show reg b.data .rsi = inFlagsS.eval env from hmb.regs .rsi _ hsic]; exact hfe, by rw [hd]; exact hlimbs0⟩
  refine walk_then hpl hwk hwf ⟨rfl, trivial⟩ hpcb hmb ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hs1 : SameOutside st.data.dmem st1.data.dmem (limW env [(0, 0, 8)]) :=
    hm1.sameOutside_within hwf hww1
  have hok1 := hon.spills_ok (ex := []) (ret := (Host.addrOf (k + 4165)).toBitVec) hff1
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    exact (eval_ptr hb0 0).trans (by simp)
  have hdf1 : st1.data.df = false := hm1.df.trans hon.df
  have hrdi : reg st1.data .rdi = c.slot 464 := (hm1.regs .rdi _ hrdi1).trans (hslot 464)
  have hrdx : reg st1.data .rdx = c.slot 144 := (hm1.regs .rdx _ hrdx1).trans (hslot 144)
  -- A slot past the return address is kept by the call's walk.
  have keep1 : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      WordAt st.data.dmem (c.slot o) n v → WordAt st1.data.dmem (c.slot o) n v :=
    fun hle hn hw ↦ hon.slot_kept hwf hm1 hww1 (by simp) hle hn (by simp) hw
  -- The call's precondition.
  have P := hon.memCallPre hrsp hdf1 hk1 hs1 (fun p hp ↦ ⟨(hok1 p hp).1.1, (hok1 p hp).1.2.1⟩)
  have hout : OutOk s.σ st1.data c.S (reg st1.data .rdi) inputBytes := by
    rw [hrdi]; exact hon.slotOut hrsp hk1 (o := 464) (n := inputBytes) (by decide) (by decide)
  have hflags : FlagsArg (reg st1.data .rsi) fl := by
    rw [show reg st1.data .rsi = inFlagsS.eval env from hm1.regs .rsi _ hrsi1]
    exact hfe
  have hlimbs : LimbsAt st1.data.dmem (reg st1.data .rdx) (readLimbs s0.mem offs s0.r.fp) := by
    rw [hrdx]
    intro cc hc
    have hcc : cc < 17 := by simpa [readLimbs, hrl] using hc
    have h := hlimbs0 cc hc
    rw [slot_off, slot_off] at h ⊢
    exact ⟨keep1 (by omega) (by decide) h.1, keep1 (by omega) (by decide) h.2⟩
  have hap : Apart (reg st1.data .rdx) (16 * 17) (reg st1.data .rdi) inputBytes := by
    rw [hrdx, hrdi]
    unfold Apart
    rw [slot_toNat hnw (o := 144) (by decide), slot_toNat hnw (o := 464) (by decide)]
    have : inputBytes = 216 := rfl
    omega
  refine call_leafQ (env := env) hpc1 (hIn s.σ fl (readLimbs s0.mem offs s0.r.fp))
    ⟨P.rt, hdf1, hout, hflags, by simp [readLimbs, hrl],
      by rw [hrdx]; exact hon.slotOut hrsp hk1 (o := 144) (n := 16 * 17) (by decide) (by decide), hlimbs, hap⟩
    fun st2 hpc2 hrsp2 hpost ↦ ?_
  -- Back from `keccak_input` (4165).
  obtain ⟨hdf2, hrp, -, hres⟩ := hpost
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  have hcall : ∀ p, InRange (reg st1.data .rdi) inputBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := fun p hp ↦ by
    rw [hrdi] at hp
    exact hon.slot_spill (o := 464) (n := inputBytes) (by decide) (by decide) (by decide) hp
  obtain ⟨σ2, tb2, hon2, hstep2, -, hkeep2⟩ :=
    hon.of_frameCall hrsp hdf1 hk1 hs1 (fun p hp ↦ (hok1 p hp).1) hcall hrp hdf2 hout.2.2.1
      (eb := []) (fun b ↦ by simp) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) hrsp2' hbaby
  set s2 : LS := { s with σ := σ2, tb := tb2 } with hs2
  -- A slot off the result is kept by the call.
  have keep2 : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → (o + n ≤ 464 ∨ 680 ≤ o) →
      WordAt st1.data.dmem (c.slot o) n v → WordAt st2.data.dmem (c.slot o) n v :=
    fun hle hn hd hw ↦ wordAt_keep hw fun p hp ↦ hkeep2 p
      (E2.frame_of_walk hnw (E3.slot_above hnw hle hn hp))
      (by rw [hrdi]; exact slot_off_slot hnw hle hn (by decide) (by decide) (by
        have : inputBytes = 216 := rfl; omega) hp)
  have kl12 : KeepsSlots c st.data st2.data := fun p hp ↦ by
    have hnin : ¬ InRange (reg st1.data .rdi) inputBytes p := fun hin ↦ by
      rw [hrdi] at hin
      exact (hon.slot_spill (o := 464) (n := inputBytes) (by decide) (by decide) (by decide)
        hin).2.2 hp
    rw [hkeep2 p (local_inFrame (hl := false) hnw (.inl hp)) hnin]
    exact hs1 p fun hw ↦ (hok1 p hw).2 (.inl hp)
  have hst2 : Step c s0 s2 [] m0 st2.data := Step.trans h0 hon hL.step hstep2
  obtain ⟨-, hsks, -, -, hshk⟩ := hL.same
  -- The result's walk (4165).
  set env2 := c.env st2.data [] [] 0 with henv2
  have hb0₂ : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf2 : env2.WFRo := hon2.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match env2 sNone st2.data := hon2.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  -- The result's tag, `0` or `1`.
  have htagE : ∀ {t : Nat}, t < 2 →  WordAt st2.data.dmem (reg st1.data .rdi) 8 t →
      errC.eval env2 = decide (t = 1) := fun {t} ht hw ↦ by
    rw [hrdi] at hw
    have h4 := wordAt_low (n := 4) (m := 4) hw
    rw [Nat.mod_eq_of_lt (by omega)] at h4
    exact eq32_one_eval (slot_load (o := 464) h4) (by omega)
  obtain ⟨⟨hmE, hrspE⟩, hwwO, hffO, hrspO, hrbxO, hraxO, hcp, hcpF⟩ := inR_leaves
  -- The `Ok` leaf: the lanes copied from the result to `464(%rsp)` and `752(%rsp)`.
  have hcopy : ∀ l < 25, ∀ t < 8,
      findWrite 0 (472 + 8 * l + t) wInR.S1.mem = some (.load 0 (480 + 8 * l) 8, t) ∧
      findWrite 0 (760 + 8 * l + t) wInR.S1.mem = some (.load 0 (480 + 8 * l) 8, t) := by
    intro l hl t ht
    have h := List.all_eq_true.mp (List.all_eq_true.mp hcp l (List.mem_range.mpr hl)) t
      (List.mem_range.mpr ht)
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  have hlanes : VecHdrAt st2.data.dmem c.la s0.hk s0.ks.size := by
    have := hon2.held.lanes; rw [← hsks, ← hshk]; exact this
  have hroom : roomL.eval env2 = !decide (s0.ks.size = s0.hk.cap.toNat) := by
    show (!(SBool.cmp .eq .W64 (.load 4 16 8) (.load 4 0 8)).eval env2) = _
    rw [eq64_eval (env := env2) (a := .load 4 16 8) (b := .load 4 0 8) (x := s0.ks.size)
      (y := s0.hk.cap.toNat) (la_load hlanes.2.2.1)
      (la_load (by simpa using hlanes.1)) (by have := hlanes.2.2.2; have := s0.hk.cap.isLt; omega)
      s0.hk.cap.isLt]
  have okLeaf : ∀ st3 : MachineState, Match env2 wInR.S1 st3.data → errC.eval env2 = false →
      ∃ lanes, InputDone c s0 L m0 offs fl pb out lanes s2 st3.data := by
    intro st3 hm3 hc3
    obtain ⟨lanes, hki⟩ : ∃ lanes, keccakInputOf fl (readLimbs s0.mem offs s0.r.fp) = some lanes := by
      cases hki : keccakInputOf fl (readLimbs s0.mem offs s0.r.fp) with
      | some lanes => exact ⟨lanes, rfl⟩
      | none =>
        simp only [hki] at hres
        have h1 := htagE (by decide) hres.1
        rw [hc3] at h1
        simp at h1
    simp only [hki] at hres
    obtain ⟨hon3, hkl3, hst3⟩ := hon2.leaf hwf2 hm3 hrspO hwwO (hl := false) hffO
    have keep3 : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → (o + n ≤ 464 ∨ 960 ≤ o) →
        (o + n ≤ 1024 ∨ 1224 ≤ o) → (o + n ≤ 2072 ∨ 2080 ≤ o) →
        WordAt st.data.dmem (c.slot o) n v → WordAt st3.data.dmem (c.slot o) n v :=
      fun hle hn h1 h2 h3 hw ↦ hon2.slot_kept hwf2 hm3 hwwO (by simp) hle hn
        (by simp [inLim]; omega) (keep2 hle hn (by omega) (keep1 hle hn hw))
    have hv : ∀ l (hl : l < 25), ((Sym.load 0 (480 + 8 * l) 8).eval env2).toNat = lanes[l].toNat :=
      fun l hl ↦ by
        have hw := hres.2.1 l hl
        rw [hrdi, slot_off, show 464 + (8 + 8 * l) = 472 + 8 * l by omega] at hw
        show (env2.load 0 (480 + 8 * l) 8).toNat = _
        rw [show 480 + 8 * l = 472 + 8 * l + 8 by omega,
          show env2.load 0 (472 + 8 * l + 8) 8 = BitVec.ofNat 64 lanes[l].toNat from slot_load hw,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    have hent := hL.ent
    refine ⟨lanes, hon3, Step.trans h0 hon2 hst2 hst3,
      fun p hp ↦ (hkl3 p (.inl hp)).trans ((kl12 p hp).trans (hL.keeps p hp)), hL.same,
      fun w hw ↦ ?_,
      ⟨fun i hi ↦ keep3 (by omega) (by omega) (by omega) (by omega) (by omega) (hent.offs i hi),
        keep3 (by decide) (by decide) (by decide) (by decide) (by decide) hent.flags,
        keep3 (by decide) (by decide) (by decide) (by decide) (by decide) hent.w1344,
        keep3 (by decide) (by decide) (by decide) (by decide) (by decide) hent.w1348⟩,
      keep3 (by decide) (by decide) (by decide) (by decide) (by decide) hL.out,
      keep3 (by decide) (by decide) (by decide) (by decide) (by decide) hL.pb, hreads, hki,
      fun l hl ↦ ?_, fun l hl ↦ ?_, hL.bound, hL.inr, ?_, ?_, ?_,
      fun i hi ↦ keep3 (by omega) (by omega) (by omega) (by omega) (by omega) (hL.cn i hi)⟩
    · have hw' := hL.words w hw
      simp only [kWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact keep3 (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) hw'
    · have h := E2.FieldLimbs.Match.slotWord hm3 hb0₂ (o := 464 + 8 * l) (by omega)
        fun i hi ↦ by
          rw [show 464 + 8 * l + 8 + i = 472 + 8 * l + i by omega]; exact (hcopy l hl i hi).1
      rwa [hv l hl] at h
    · have h := E2.FieldLimbs.Match.slotWord hm3 hb0₂ (o := 752 + 8 * l) (by omega)
        fun i hi ↦ by
          rw [show 752 + 8 * l + 8 + i = 760 + 8 * l + i by omega]; exact (hcopy l hl i hi).2
      rwa [hv l hl] at h
    · exact (hm3.regs .rbx _ hrbxO).trans (la_load hlanes.2.2.1)
    · exact (hm3.regs .rax _ hraxO).trans ((eval_ptr
        (c.env_base_fixed st2.data [] [] 0 (j := 4) (r := (c.la, 24)) rfl) 0).trans (by simp))
    · -- The fill, from the result's `208` (`672(%rsp)`) to `2072(%rsp)`.
      have hw := hres.2.2
      rw [hrdi, slot_off] at hw
      have hv : ((Sym.load 0 680 8).eval env2).toNat =
          (ProverAsm.Model.Execute.keccakFill fl (readLimbs s0.mem offs s0.r.fp)).lane.toNat := by
        show (env2.load 0 (672 + 8) 8).toNat = _
        rw [slot_load (o := 672) hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
      have h := E2.FieldLimbs.Match.slotWord hm3 hb0₂ (o := 2072) (by decide) fun i hi ↦ by
        have := List.all_eq_true.mp hcpF i (List.mem_range.mpr hi)
        simpa only [decide_eq_true_eq] using this
      rwa [hv] at h
  refine walk_then hpl inR_eq hwf2 ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_,
      fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
  rotate_left
  · -- `Ok`, the `Vec<Lanes>` with room: the push (4217).
    obtain ⟨lanes, hD⟩ := okLeaf st3 hm3 hc3.2.1
    have h : roomL.eval env2 = true := hc3.1
    rw [hroom] at h
    exact hgo st3 s2 lanes (.inl ⟨hpc3, by simpa using h⟩) hD
  · -- `Ok`, the `Vec<Lanes>` full: `grow_one` (4214).
    obtain ⟨lanes, hD⟩ := okLeaf st3 hm3 hc3.2.1
    have h : roomL.eval env2 = false := hc3.1
    rw [hroom] at h
    exact hgo st3 s2 lanes (.inr ⟨hpc3, by simpa using h⟩) hD
  -- `Err`: `{closure#20}` builds the error of the `Err`'s cell, then the error exit.
  have hnone : keccakInputOf fl (readLimbs s0.mem offs s0.r.fp) = none := by
    cases hki : keccakInputOf fl (readLimbs s0.mem offs s0.r.fp) with
    | none => rfl
    | some lanes =>
      exfalso
      simp only [hki] at hres
      have h1 := htagE (by decide) hres.1
      have h2 : errC.eval env2 = true := hc3.1
      rw [h1] at h2
      simp at h2
  simp only [hnone] at hres
  obtain ⟨-, ci, hci, hcw⟩ := hres
  rw [hrdi, slot_off] at hcw
  obtain ⟨hon3, hkl3, hst3⟩ := hon2.leaf hwf2 hm3 hrspE hmE (hl := false) (by decide)
  have keep3 : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      WordAt st2.data.dmem (c.slot o) n v → WordAt st3.data.dmem (c.slot o) n v :=
    fun hle hn hw ↦ hon2.slot_kept hwf2 hm3 hmE (by simp) hle hn (by simp) hw
  -- `{closure#20}`'s call (7916).
  set env3 := c.env st3.data [] [] (Host.addrOf (k + 7923)).toBitVec with henv3
  have hb03 : env3.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf3 : env3.WFRo := hon3.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm3' : Match env3 sNone st3.data := hon3.handler_match
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hwwE, hffE, hrspE', hrdiE, hrsiE, hrdxE, hrcxE, hr8E⟩ := inE_leaf
  refine walk_then hpl inE_eq hwf3 ⟨rfl, trivial⟩ hpc3 hm3' ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
  have hk4 : Kept st3.data.dmem st4.data.dmem := hm4.kept_ro hwf3
  have hs4 : SameOutside st3.data.dmem st4.data.dmem (limW env3 [(0, 0, 8)]) :=
    hm4.sameOutside_within hwf3 hwwE
  have hok4 := hon3.spills_ok (ex := []) (ret := (Host.addrOf (k + 7923)).toBitVec) hffE
  have hrsp4 : rspOf st4.data = c.R - 8#64 := by
    show st4.data.regs.get64 .rsp = _
    rw [hm4.regs .rsp _ hrspE']
    exact (eval_ptr hb03 0).trans (by simp)
  have hdf4 : st4.data.df = false := hm4.df.trans hon3.df
  have hslot3 : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env3 = c.slot o := fun o ↦
    (eval_ptr hb03 (o + 8)).trans (slot_eq c o)
  have hrdi4 : reg st4.data .rdi = c.slot 1680 := (hm4.regs .rdi _ hrdiE).trans (hslot3 1680)
  have hrcx4 : reg st4.data .rcx = c.slot 2336 := (hm4.regs .rcx _ hrcxE).trans (hslot3 2336)
  have keep4 : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      WordAt st3.data.dmem (c.slot o) n v → WordAt st4.data.dmem (c.slot o) n v :=
    fun hle hn hw ↦ hon3.slot_kept hwf3 hm4 hwwE (by simp) hle hn (by simp) hw
  -- The `Err`'s index (R8), the cell (`2336 + 4 ci`), the program (RSI).
  have hci3 : WordAt st3.data.dmem (c.slot 472) 8 ci := keep3 (by decide) (by decide) hcw
  have hr8v : reg st4.data .r8 = BitVec.ofNat 64 ci :=
    (hm4.regs .r8 _ hr8E).trans (slot_load (o := 472) hci3)
  have hr8 : (reg st4.data .r8).toNat = ci := by
    rw [hr8v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  set cell := cellOf offs s0.r.fp ci with hcell
  have hcellW : WordAt st4.data.dmem (c.slot (2336 + 4 * ci)) 4 cell :=
    keep4 (by omega) (by decide) (keep3 (by omega) (by decide)
      (keep2 (by omega) (by decide) (.inr (by omega)) (keep1 (by omega) (by decide)
        (hL.cells ci hci))))
  have hprog3 : WordAt st3.data.dmem (c.slot 40) 8 c.ph.program.toNat :=
    hon3.slots.1 (40, 8, c.ph.program.toNat)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hrsi4 : reg st4.data .rsi = c.ph.program := (hm4.regs .rsi _ hrsiE).trans (prog_load hprog3)
  -- The call's precondition.
  have P4 := hon3.memCallPre hrsp4 hdf4 hk4 hs4 (fun p hp ↦ ⟨(hok4 p hp).1.1, (hok4 p hp).1.2.1⟩)
  have H4 : Held c s2 st4.data.dmem :=
    hon3.held.of_agree hk4 fun p hp ↦ hs4 p fun hw ↦ (hok4 p hw).1.2.1 hp
  obtain ⟨hS, hR⟩ := hon3.stackN
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hstk4 : (rspOf st4.data - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [hrsp4, KeccakGkr.toNat_sub_of_le (by rw [hR8]; omega), hR8]
  have e4 : rspOf st4.data - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp4, BitVec.ofNat_add]; abel
  have hcellA : reg st4.data .rcx + BitVec.ofNat 64 (4 * (reg st4.data .r8).toNat) =
      c.slot (2336 + 4 * ci) := by rw [hrcx4, hr8, slot_off]
  have hto := slot_toNat hnw (o := 2336 + 4 * ci) (by omega)
  have hsites : SegWalk.SitesAt st4.data.dmem c.ph.program := c.K.shared_sites _ _ _ _ _ H4.shared
  have hsoff : SegWalk.SitesOff s2.σ st4.data c.S c.ph.program := fun q hq ↦ by
    obtain ⟨hno, -, -, hst⟩ := H4.readsOk q (c.K.shared_sitesReads _ _ _ _ _ H4.shared q hq)
    refine ⟨hno, fun hs ↦ hst (inRange_mono (n := c.S + 8) (by omega) ?_)⟩
    unfold scratchRet at hs
    rwa [e4] at hs
  have hrun : ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r
      (.keccak mo tail b8 cap out xs fl) = .error .keccakInput :=
    runOp_keccak_input_error _ _ _ _ mo tail b8 cap out xs fl (cellOf offs s0.r.fp) hok hreads hnone
  refine (((hF s2.σ cell).part fun (n : TextCalls c.rt c.S) ↦ n.keccakFault s2.σ cell).at _).leaf hpc4
    ⟨P4.rt, hdf4, P4.align,
      by rw [hrdi4]; exact hon3.slotOut hrsp4 hk4 (o := 1680) (n := errBytes) (by decide) (by decide),
      by rw [hr8]; omega, by rw [hcellA]; exact hcellW,
      by rw [hcellA]; unfold NoWrap; rw [hto]; unfold NoWrap at hnw; omega,
      by rw [hcellA]; unfold Apart; rw [hto, hstk4]; omega,
      by rw [hrsi4]; exact fun d' hd' ↦ SegWalk.SitesAt.of_foot hsites fun q hq ↦ hd' q (hsoff q hq).2,
      by rw [hrsi4]; exact hsoff, H4.errConstsAt hrsp4⟩
    (fun st5 hpc5 hrsp5 hQ ↦ ?_) fun st' h ↦ .done _ (herr st' (.inr ((h.imp (hon3.wide hk4 hs4 (fun p hp ↦ (hok4 p hp).1.2.1) hrsi4)).with ⟨_, hrun⟩)) hnone)
  -- Back from `{closure#20}` (7923): the loop's state with the runtime's, the error at `1680`.
  obtain ⟨hdf5, σ5, eb, f, hrp5, hno5, hnew5, hf8, hswap5, hhand5, hhk5⟩ := hQ
  have hrsp5' : rspOf st5.data = c.R := by rw [hrsp5, hrsp4]; exact BitVec.sub_add_cancel _ _
  have hout5 : ∀ p, InRange (reg st4.data .rdi) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s2 p ∧ ¬ slotBytes c p := fun p hp ↦ by
    rw [hrdi4] at hp
    exact hon3.slot_spill (o := 1680) (n := errBytes) (by decide) (by decide) (by decide) hp
  obtain ⟨σ6, tb6, eb6, hon5, hstep5, hnew6, hfresh, hkeep5⟩ :=
    hon3.of_errNew (f := f) hrsp4 hdf4 hk4 hs4 (fun p hp ↦ (hok4 p hp).1) hout5
      (by unfold SegWalk.ErrNewPost; exact ⟨hdf5, σ5, eb, hrp5, hno5, hnew5, hswap5, hhand5, hhk5⟩)
      hrsp5' hbaby
  rw [hrdi4] at hnew6
  have htag5 : WordAt st5.data.dmem (c.slot 1680 + 24#64) 4 9 :=
    WalkMem.NewErrAt.tag hnew6 (by decide) fun i hi ↦ by
      rw [hf8 i (by omega)]; simp only [keccakFaultBytes, hi, ↓reduceIte]
  have hst5 : Step c s0 { s2 with σ := σ6, tb := tb6 } eb6 m0 st5.data :=
    Step.trans h0 hon3 (Step.trans h0 hon2 hst2 hst3) hstep5
  -- The error's copy and the error exit (7658).
  obtain ⟨lvE, hwE, hlvE⟩ := inEr_ok
  refine (err_tailG hpl hon5 hpc5 (oo := 1680) (by decide) hnew6 htag5 (by decide)
    (hon3.pcIs_dx hm4 (by simp [dxOk, hrdxE]))
    (bd := []) (fun _ h ↦ absurd h List.not_mem_nil) hwE hlvE).mono ?_
  rintro st6 (⟨hpc6, hon6, kl6, hlift, herrAt⟩ | hstop6)
  · refine herr st6 (.inl ⟨fun p hp ↦ ?_,
      .inr (.inr ⟨hpc6, _, eb6, .keccakInput, hon6, hlift hst5, herrAt, hfresh, hrun⟩)⟩) hnone
    have e5 : st5.data.dmem.get? p = st4.data.dmem.get? p :=
      hkeep5 p (local_inFrame (hl := false) hnw (.inl hp)) fun hin ↦
        (hon3.slot_spill (o := 1680) (n := errBytes) (by decide) (by decide) (by decide)
          (by rw [hrdi4] at hin; exact hin)).2.2 hp
    exact (kl6 p (.inl hp)).trans (e5.trans ((hs4 p fun hw ↦ (hok4 p hw).2 (.inl hp)).trans
      ((hkl3 p (.inl hp)).trans ((kl12 p hp).trans (hL.keeps p hp)))))
  · exact herr st6 (.inr (hstop6.with ⟨_, hrun⟩)) hnone

end

#guard_axioms input_ok

end ProverX64V3Clmul.Execute.WalkMem.E5.Pre
