module

public import ProverX64V3Clmul.Execute.ExecOnce.DropFree

/-!
# `execute_once` (x86-64): the drops after the run, and the return (1273 to the return)

After an error of `segments::run` or `walk::<Mem>`, or a segment's failed check (`Ok(None)`), the function drops
the `Run`'s words, the `Mem` and the plan, and returns with the result written before:

- `end_run`: `c1273` to `c3005`: `bytecode_count`'s buffer, the `RowSet`, the `Mem`; `run.prof`'s `free` (1286)
  is dead, as `run.prof` is `None` (ghost 185, `prof_ghost`);
- `end_plan`: `c3005`, where every path joins, to `ret`: the plan's three buffers (`at`, the hints' lists,
  `hint_streams`);
- `end_streams`, `end_gpow`: the same `free`s on the `Execution`'s path, `streams`' buffer (2916) and `GPow`'s five
  (2974 to 3005);
- `end_ret`: the return: the runtime with the blocks `keep` still the function's (the result's and the
  `Vec`'s), the result, the `Vec` and those blocks as at `d1`.

The memory after the run is `d1`, the ghosts `g0`. What the cut before gives (`EndRun`): `run.prof`'s word, the
`RowSet` at `848(%rsp)` in the tables `rh` and the `Mem` at `1488(%rsp)` in the blocks `hm`, both from the run's
post; an error leaves the `RowSet` taken (`RunTaken`: six empty tables).

The hypotheses the steps name, each open:

- `PX` at `c1273`: the function's blocks distinct (`RtX.nodup`) and the hole kept (`RtX.hole`). Producer: the
  posts of `segments::run` and `walk::<Mem>`, by the conjuncts `Disjoint (bl' ++ eb ++ tn)` and `HoleKept`
  (approved, owner WalkMemPost).
- `XOff`: `X`, the bytes of `TABLE`, the `Vec`'s old buffer and the pool, off the stack, the result and the
  `Vec`. Producer: `ExecuteOncePre` (EO-CONTRACT-1).
- `EoLabs`, `Entry`: as `ExecOnce.EnvStep`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions Disjoint)
open ProverX64V3Clmul.Execute.SegRun (inRange_addr)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowSetAt rowSetBlocks MemHdrs MemFullAt memBytes memFoot pageRegs)
open ProverX64V3Clmul.Execute.WalkMem.Glue (RowSetDropSpecH)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- `cmpq $0` on a capacity, ghost `j`. -/
def capZero (j : Nat) : SBool := .cmp .eq .W64 (.var j) (.lit 0)

/-- `cmpq $0; jle` on `run.prof`'s capacity (1283): at most `0` as a signed word. -/
def profLe : SBool :=
  .or (.not (.beq (.msb .W64 (.var 185)) (.cmp .subV .W64 (.var 185) (.lit 0)))) (.cmp .eq .W64 (.var 185) (.lit 0))

/-- **What the run left in the frame**, in the memory `d1`: `run.prof` `None`, the `RowSet` and the `Mem`, the
latter in every memory that agrees with `d1` on the bytes kept and its blocks (`mem_stable`). -/
structure EndRun (c : Call) (R : BitVec 64 → Prop) (g0 : Nat → BitVec 64) (d1 : MachineData)
    (rh : List RowsHdr) (hm : MemHdrs) (y : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow) : Prop where
  prof : (g0 185).toNat = 2 ^ 64 - 1
  rows : RowSetAt d1.dmem (c.fr.base + BitVec.ofNat 64 856) rh
  mem : ∀ d : DataMem, (∀ a, KeptB c R a ∨ InRegions (hm.blocks y) a → d.get? a = d1.dmem.get? a) →
    MemFullAt d (c.fr.base + BitVec.ofNat 64 1496) hm y

/-- The plan's blocks: `at`'s (`n1` bytes), the hints' lists' (`n2`), `hint_streams`' (`n3`). -/
def planBlk (g0 : Nat → BitVec 64) (n1 n2 n3 : Nat) (keep : List Region) : List Region :=
  capBlock (g0 31) (g0 32, n1) ++ (capBlock (g0 35) (g0 34, n2) ++ (capBlock (g0 69) (g0 70, n3) ++ keep))

/-- The run's blocks at `c1273`, then the rest: `bytecode_count`'s (`n0` bytes), the `RowSet`'s, the `Mem`'s. -/
def runBlk (g0 : Nat → BitVec 64) (n0 : Nat) (rh : List RowsHdr) (hm : MemHdrs)
    (y : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow) (rest : List Region) : List Region :=
  capBlock (g0 182) (g0 183, n0) ++ (rowSetDrop rh ++ (hm.blocks y ++ rest))

/-- `GPow`'s five buffers from the `i`th on (`strides`, the two `Index`es' slots and tags), then the rest. -/
def gpowBlk (g0 : Nat → BitVec 64) (i n1 n2 n3 n4 n5 : Nat) (rest : List Region) : List Region :=
  let r4 := capBlock (g0 226) (g0 227, n5) ++ rest
  let r3 := capBlock (g0 224) (g0 225, n4) ++ r4
  let r2 := capBlock (g0 222) (g0 223, n3) ++ r3
  let r1 := capBlock (g0 220) (g0 221, n2) ++ r2
  match i with
  | 0 => capBlock (g0 218) (g0 219, n1) ++ r1
  | 1 => r1
  | 2 => r2
  | 3 => r3
  | _ => r4

end

public section

/-! ## The tests -/

theorem capZero_eval [Kraken.Labels] {E : Env} {j : Nat} :
    (capZero j).eval E = decide (E.vars j = 0#64) := by
  simp only [capZero, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

/-- `run.prof` is `None`: its `free` (1286) is dead. -/
theorem profLe_none [Kraken.Labels] {E : Env} (h : (E.vars 185).toNat = 2 ^ 64 - 1) :
    profLe.eval E = true := by
  have hv : E.vars 185 = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_allOnes])
  show ((!((low .W64 (E.vars 185)).msb == CmpOp.subV.apply .W64 (E.vars 185) (BitVec.ofNat 64 0))) ||
    CmpOp.eq.apply .W64 (E.vars 185) (BitVec.ofNat 64 0)) = true
  rw [hv]
  decide +kernel

/-- **The `Mem` in every memory that agrees** with `d1` on the bytes kept and its blocks, the static empty group of
an empty links' table among the bytes read (`R`). -/
theorem mem_stable {c : Call} {R : BitVec 64 → Prop} {d1 : MachineData} {hm : MemHdrs}
    {y : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow}
    (H : MemFullAt d1.dmem (c.fr.base + BitVec.ofNat 64 1496) hm y)
    (hD : Disjoint ((c.fr.base + BitVec.ofNat 64 1496, memBytes) :: hm.blocks y))
    (hE : hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧ BytesAt d1.dmem hm.ctrl (List.replicate 16 0xFF))
    (hEp : hm.t.mask = 0 → ∀ q ∈ (c.fr.base + BitVec.ofNat 64 1496, memBytes) :: pageRegs hm.pg y.pages,
      Apart hm.ctrl 16 q.1 q.2)
    (hR : hm.t.mask = 0 → ∀ a, InRange hm.ctrl 16 a → R a) (d : DataMem)
    (h : ∀ a, KeptB c R a ∨ InRegions (hm.blocks y) a → d.get? a = d1.dmem.get? a) :
    MemFullAt d (c.fr.base + BitVec.ofNat 64 1496) hm y := by
  refine H.agree hD hE hEp fun p hp ↦ h p ?_
  rcases hp with ⟨r, hr, hp⟩ | ⟨h0, hp⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hp
      have hi' : i < 768 := hi
      refine .inl (.inl ?_)
      show InRange _ _ (c.fr.base + BitVec.ofNat 64 1496 + BitVec.ofNat 64 i)
      rw [show c.fr.base + BitVec.ofNat 64 1496 + BitVec.ofNat 64 i =
        c.fr.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 (1488 + i) by
          rw [addr_add, addr_add]; congr 2; omega]
      have hF : frameSize = 2896 := rfl
      exact SegWalk.inRange_of_lt _ (show 1488 + i < frameSize by omega)
    · exact .inr ⟨r, hr, hp⟩
  · exact .inl (.inr (.inr (.inr (hR h0 p hp))))

/-! ## The steps -/

variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop} {Lr bl' : List Region} {g0 : Nat → BitVec 64}
  {d1 : MachineData}

/-- **A `Vec`'s drop**: `cmpq $0` on its capacity (ghost `z`), then `free` of its buffer (ghost `q`): from its
two leaves to the next cut, the buffer given back. -/
theorem vec_step (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hfree : FreeSpec c.rt c.S) {A B : Cut2}
    {p : Nat} (hT : DropA A) (hN : DropB B p) {z q n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X A (PX c X R Lr g0 d1 (capBlock (g0 z) (g0 q, n) ++ bl')) g st) {S0 S1 : SState}
    {cnd : SBool} (hcnd : cnd.eval (A.envAt k g st.data) = decide (g z = 0#64))
    (hk : edgeOk2 [] A B p S0 limE = true ∧ callOk2 [] [] [] A B p S1 limE [] [] = true)
    (hW : writesWithin S0 [(0, 0, 8)] = true ∧ writesWithin S1 [(0, 0, 8)] = true)
    (hr : S1.reg .rsp = some (.ptr 0 0) ∧ S1.reg .rdi = some (.var q)) :
    (∀ st', Match (A.envAt k g st.data) S0 st'.data → cnd.eval (A.envAt k g st.data) = true →
      st'.pc = Host.addrOf (k + B.i) → AtX k c X B (PX c X R Lr g0 d1 bl') g st') ∧
    ∀ st1, Match (A.envAt k g st.data) S1 st1.data → cnd.eval (A.envAt k g st.data) = false →
      Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i) →
      Eventually (step1 Host.exe) (fun st' ↦ AtX k c X B (PX c X R Lr g0 d1 bl') g st') st1 := by
  have hP : PX c X R Lr g0 d1 (capBlock (g0 z) (g0 q, n) ++ bl') g st.data := hA.p
  refine ⟨fun st' hm hc hpc ↦ ?_, fun st1 hm hc hpc ↦ ?_⟩
  · have hz : g0 z = 0 := (hP.ghosts z).symm.trans (of_decide_eq_true (hcnd.symm.trans hc))
    have e : capBlock (g0 z) (g0 q, n) = [] := by
      unfold capBlock
      rw [ite_eq_left hz]
    rw [e] at hA
    exact drop_edge he hX hT hN hA hm hpc hk.1 hW.1
  · have hz : g0 z ≠ 0 := fun h ↦
      of_decide_eq_false (hcnd.symm.trans hc) ((hP.ghosts z).trans h)
    have e : capBlock (g0 z) (g0 q, n) = [(g0 q, n)] := by
      unfold capBlock
      rw [ite_eq_right hz]
    rw [e] at hA
    have hP1 := PX.leaf he hX hT hA hm hW.2
    exact drop_call he hl hX hT hN (fb := [(g0 q, n)]) hA hm hpc rfl (clim := []) hk.2 hW.2 (by decide) hr.1
      fun _ hrt hpre ↦ free_gives hfree hrt hpre hP1.df ((hm.regs .rdi _ hr.2).trans (hP.ghosts q))

omit [Host] in
/-- The cuts of the drops, as cuts to leave from. -/
theorem dropA_run : DropA c1273 ∧ DropA c1279 ∧ DropA c1283 ∧ DropA c1287 ∧ DropA c1290 ∧ DropA c3005 ∧
    DropA c3011 ∧ DropA c3017 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

omit [Host] in
/-- A cut over `rs2`'s regions is one the drops reach. -/
theorem DropA.to {A : Cut2} (h : DropA A) (ha : A.aliases = []) : DropB A 12 where
  rs := ⟨[(52, 32), (156, 16)], h.rs⟩
  len := by rw [h.rs]; decide
  dirty := h.dirty
  aliases := ha
  bounds := .inr ⟨h.bounds, h.rs⟩

omit [Host] in
theorem dropB_ret : DropB ret 10 := ⟨⟨[], rfl⟩, by decide, rfl, rfl, .inl rfl⟩

/-- **The run's drops** (1273 to 3005). -/
theorem end_run (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R)
    (hfree : FreeSpec c.rt c.S) (hrows : RowSetDropSpecH c.rt c.S) (hmem : MemDropSpec c.rt c.S)
    {rh : List RowsHdr} {hm : MemHdrs} {y : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow}
    (hE : EndRun c R g0 d1 rh hm y) {n0 : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X c1273 (PX c X R Lr g0 d1 (runBlk g0 n0 rh hm y bl')) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c3005 (PX c X R Lr g0 d1 bl') g st') st := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -⟩ := dropA_run
  obtain ⟨w1, w2, w3, w4, -, w6, w7, -⟩ := lim_drops
  -- `bytecode_count`'s buffer
  have s1 := vec_step he hl hX hfree a1 (a2.to rfl) (z := 182) (q := 183) hA (cnd := capZero 182)
    capZero_eval ok_c1273 ⟨w1, w2⟩ call_c1273_1
  have e1 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c1279 (PX c X R Lr g0 d1 (rowSetDrop rh ++ (hm.blocks y ++ bl'))) g st') st :=
    At2.walk hp hA wv1273 ⟨trivial, rfl, trivial⟩
      ⟨fun st' ⟨hm', hc, hpc⟩ ↦ .done _ (s1.1 st' hm' hc.1 hpc),
        fun st1 ⟨hm', hc, hpc⟩ ↦ s1.2 st1 hm' hc.1 hpc, trivial⟩
  refine e1.bind fun st2 hA2 ↦ ?_
  -- the `RowSet`
  have e2 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c1283 (PX c X R Lr g0 d1 (hm.blocks y ++ bl')) g st') st2 := by
    refine At2.walk hp hA2 wv1279 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm', _, hpc⟩ ↦ ?_, trivial⟩
    have hP1 := PX.leaf he hX a2 hA2 hm' w3
    have hrdi : reg st1.data .rdi = c.fr.base + BitVec.ofNat 64 856 := by
      rw [show reg st1.data .rdi = _ from hm'.regs .rdi _ call_c1279_0.2]
      show (c1279.envAt k g st2.data).base 0 + BitVec.ofInt 64 856 = _
      rw [(env_bases (more := []) a2.rs g st2.data).1, show g 17 = c.fr.base from hA2.fixed.base_eq.trans rfl,
        show BitVec.ofInt 64 856 = BitVec.ofNat 64 856 from rfl]
    have hR : RowSetAt st1.data.dmem (c.fr.base + BitVec.ofNat 64 856) rh :=
      WalkMem.rowSetAt_move hE.rows (fun i hi ↦ hP1.same _ (.inl (.inl (by
        rw [show c.fr.base + BitVec.ofNat 64 856 + BitVec.ofNat 64 i =
          c.fr.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 (848 + i) by
            rw [addr_add, addr_add]; congr 2; omega]
        have hF : frameSize = 2896 := rfl
        exact SegWalk.inRange_of_lt _ (show 848 + i < frameSize by omega)))))
        fun a ⟨b, hb, hin⟩ ↦ hP1.same a (.inr
          ⟨b, List.mem_append_left _ ((rowSetDrop_perm rh).mem_iff.mpr hb), hin⟩)
    have hrsp1 := drop_rsp a2 hA2 hm' call_c1279_0.1
    have hk1 : Kept c.m0.dmem st1.data.dmem := hA2.kept.trans (hm'.kept_ro hA2.wf)
    exact drop_call he hl hX a2 (a3.to rfl) (fb := rowSetDrop rh) hA2 hm' hpc rfl ok_c1279 w3 (by decide)
      call_c1279_0.1 fun _ hrt hpre ↦ rowSet_gives hrows he hX hrt hpre hP1.df hrsp1 hk1 hrdi hR
  refine e2.bind fun st3 hA3 ↦ ?_
  -- `run.prof`: `None`
  have hP3 : PX c X R Lr g0 d1 (hm.blocks y ++ bl') g st3.data := hA3.p
  have hle : profLe.eval (c1283.envAt k g st3.data) = true :=
    profLe_none ((congrArg BitVec.toNat (hP3.ghosts 185)).trans hE.prof)
  have e3 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c1287 (PX c X R Lr g0 d1 (hm.blocks y ++ bl')) g st') st3 :=
    At2.walk hp hA3 wv1283 ⟨trivial, rfl, trivial⟩
      ⟨fun st' ⟨hm', _, hpc⟩ ↦ .done _ (drop_edge he hX a3 (a4.to rfl) hA3 hm' hpc ok_c1283.1 w4),
        fun _ ⟨_, hc, _⟩ ↦ absurd (hle.symm.trans hc.1) (by decide), trivial⟩
  refine e3.bind fun st4 hA4 ↦ ?_
  -- the `Mem`
  have e4 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c1290 (PX c X R Lr g0 d1 bl') g st') st4 := by
    refine At2.walk hp hA4 wv1287 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm', _, hpc⟩ ↦ ?_, trivial⟩
    have hP1 := PX.leaf he hX a4 hA4 hm' w6
    have hrdi : reg st1.data .rdi = c.fr.base + BitVec.ofNat 64 1496 := by
      rw [show reg st1.data .rdi = _ from hm'.regs .rdi _ call_c1287_0.2]
      show (c1287.envAt k g st4.data).base 0 + BitVec.ofInt 64 1496 = _
      rw [(env_bases (more := []) a4.rs g st4.data).1, show g 17 = c.fr.base from hA4.fixed.base_eq.trans rfl,
        show BitVec.ofInt 64 1496 = BitVec.ofNat 64 1496 from rfl]
    have hM := hE.mem st1.data.dmem fun a ha ↦ hP1.same a (ha.imp_right
      fun ⟨b, hb, hin⟩ ↦ ⟨b, List.mem_append_left _ hb, hin⟩)
    have hrsp1 := drop_rsp a4 hA4 hm' call_c1287_0.1
    have hk1 : Kept c.m0.dmem st1.data.dmem := hA4.kept.trans (hm'.kept_ro hA4.wf)
    exact drop_call he hl hX a4 (a5.to rfl) (fb := hm.blocks y) hA4 hm' hpc rfl ok_c1287 w6 (by decide)
      call_c1287_0.1 fun _ hrt hpre ↦ mem_gives hmem he hX hrt hpre hP1.df hrsp1 hk1 hrdi hM
  refine e4.bind fun st5 hA5 ↦ ?_
  -- the join
  exact At2.walk hp hA5 wv1290 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm', _, hpc⟩ ↦ .done _ (drop_edge he hX a5 (a6.to rfl) hA5 hm' hpc ok_c1290 w7), trivial⟩

/-- `streams`' buffer on the `Execution`'s path (2916 to 2922). -/
theorem end_streams (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R)
    (hfree : FreeSpec c.rt c.S) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X c2916 (PX c X R Lr g0 d1 (capBlock (g0 180) (g0 181, n) ++ bl')) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c2922 (PX c X R Lr g0 d1 bl') g st') st := by
  have a1 : DropA c2916 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a2 : DropA c2922 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have s1 := vec_step he hl hX hfree a1 (a2.to rfl) (z := 180) (q := 181) hA (cnd := capZero 180)
    capZero_eval ok_c2916 ⟨lim_gpow.1, lim_gpow.2.1⟩ call_c2916_1
  exact At2.walk hp hA wv2916 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s1.1 st' hm hc.1 hpc), fun st1 ⟨hm, hc, hpc⟩ ↦ s1.2 st1 hm hc.1 hpc,
      trivial⟩

/-- **`GPow`'s five buffers**, on the `Execution`'s path (2974 to 3005), where the paths join. -/
theorem end_gpow (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R)
    (hfree : FreeSpec c.rt c.S) {n1 n2 n3 n4 n5 : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X c2974 (PX c X R Lr g0 d1 (gpowBlk g0 0 n1 n2 n3 n4 n5 bl')) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c3005 (PX c X R Lr g0 d1 bl') g st') st := by
  have a2974 : DropA c2974 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a2980 : DropA c2980 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a2986 : DropA c2986 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a2992 : DropA c2992 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a2998 : DropA c2998 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a3005 : DropA c3005 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := lim_gpow
  have s1 := vec_step he hl hX hfree a2974 (a2980.to rfl) (z := 218) (q := 219) hA
    (cnd := capZero 218) capZero_eval ok_c2974 ⟨w1, w2⟩ call_c2974_1
  have e1 : Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c2980 (PX c X R Lr g0 d1 (gpowBlk g0 1 n1 n2 n3 n4 n5
      bl')) g st') st :=
    At2.walk hp hA wv2974 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s1.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s1.2 st1 hm hc.1 hpc, trivial⟩
  refine e1.bind fun st2 hA2 ↦ ?_
  have s2 := vec_step he hl hX hfree a2980 (a2986.to rfl) (z := 220) (q := 221) hA2
    (cnd := capZero 220) capZero_eval ok_c2980 ⟨w3, w4⟩ call_c2980_1
  have e2 : Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c2986 (PX c X R Lr g0 d1 (gpowBlk g0 2 n1 n2 n3 n4 n5
      bl')) g st') st2 :=
    At2.walk hp hA2 wv2980 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s2.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s2.2 st1 hm hc.1 hpc, trivial⟩
  refine e2.bind fun st3 hA3 ↦ ?_
  have s3 := vec_step he hl hX hfree a2986 (a2992.to rfl) (z := 222) (q := 223) hA3
    (cnd := capZero 222) capZero_eval ok_c2986 ⟨w5, w6⟩ call_c2986_1
  have e3 : Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c2992 (PX c X R Lr g0 d1 (gpowBlk g0 3 n1 n2 n3 n4 n5
      bl')) g st') st3 :=
    At2.walk hp hA3 wv2986 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s3.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s3.2 st1 hm hc.1 hpc, trivial⟩
  refine e3.bind fun st4 hA4 ↦ ?_
  have s4 := vec_step he hl hX hfree a2992 (a2998.to rfl) (z := 224) (q := 225) hA4
    (cnd := capZero 224) capZero_eval ok_c2992 ⟨w7, w8⟩ call_c2992_1
  have e4 : Eventually (step1 Host.exe) (fun st' ↦ AtX k c X c2998 (PX c X R Lr g0 d1 (gpowBlk g0 4 n1 n2 n3 n4 n5
      bl')) g st') st4 :=
    At2.walk hp hA4 wv2992 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s4.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s4.2 st1 hm hc.1 hpc, trivial⟩
  refine e4.bind fun st5 hA5 ↦ ?_
  have s5 := vec_step he hl hX hfree a2998 (a3005.to rfl) (z := 226) (q := 227) hA5
    (cnd := capZero 226) capZero_eval ok_c2998 ⟨w9, w10⟩ call_c2998_1
  exact At2.walk hp hA5 wv2998 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s5.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s5.2 st1 hm hc.1 hpc, trivial⟩

/-- **The plan's drops**, where every path joins (3005 to 3023). -/
theorem end_plan (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R)
    (hfree : FreeSpec c.rt c.S) {n1 n2 n3 : Nat} {keep : List Region} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtX k c X c3005 (PX c X R Lr g0 d1 (planBlk g0 n1 n2 n3 keep)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtX k c X ret (PX c X R Lr g0 d1 keep) g st') st := by
  obtain ⟨-, -, -, -, -, a6, a7, a8⟩ := dropA_run
  obtain ⟨-, -, -, -, -, -, -, w8, w9, w10, w11, w12, w13⟩ := lim_drops
  have s1 := vec_step he hl hX hfree a6 (a7.to rfl) (z := 31) (q := 32) hA
    (cnd := .cmp .eq .W64 (.bin .and .W64 (.var 31) (.var 31)) (.lit 0)) zE ok_c3005 ⟨w8, w9⟩ call_c3005_1
  have e1 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c3011 (PX c X R Lr g0 d1
        (capBlock (g0 35) (g0 34, n2) ++ (capBlock (g0 69) (g0 70, n3) ++ keep))) g st') st :=
    At2.walk hp hA wv3005 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s1.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s1.2 st1 hm hc.1 hpc, trivial⟩
  refine e1.bind fun st2 hA2 ↦ ?_
  have s2 := vec_step he hl hX hfree a7 (a8.to rfl) (z := 35) (q := 34) hA2 (cnd := capZero 35)
    capZero_eval ok_c3011 ⟨w10, w11⟩ call_c3011_1
  have e2 : Eventually (step1 Host.exe) (fun st' ↦
      AtX k c X c3017 (PX c X R Lr g0 d1 (capBlock (g0 69) (g0 70, n3) ++ keep)) g st') st2 :=
    At2.walk hp hA2 wv3011 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s2.1 st' hm hc.1 hpc),
      fun st1 ⟨hm, hc, hpc⟩ ↦ s2.2 st1 hm hc.1 hpc, trivial⟩
  refine e2.bind fun st3 hA3 ↦ ?_
  have s3 := vec_step he hl hX hfree a8 dropB_ret (z := 69) (q := 70) hA3 (cnd := capZero 69)
    capZero_eval ok_c3017 ⟨w12, w13⟩ call_c3017_1
  exact At2.walk hp hA3 wv3017 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (s3.1 st' hm hc.1 hpc), fun st1 ⟨hm, hc, hpc⟩ ↦ s3.2 st1 hm hc.1 hpc,
      trivial⟩

/-- **The return** (3023 on): as the contract asks, the blocks `keep` the function's, the result, the `Vec`, the
bytes read and those blocks as in `d1`. -/
theorem end_ret (hp : Placed code k) (he : Entry c) (hX : XOff c X R) {keep : List Region}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtX k c X ret (PX c X R Lr g0 d1 keep) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧
      Saved c.m0 st'.data ∧
      SameOutside c.m0.dmem st'.data.dmem (fun a ↦ InLim (ret.envAt k g st.data) (ret.dirty ++ lim0) a ∨
        c.fr.Heapish a ∨ (c.fr.Out a ∨ X a) ∨ Unm c.m0 a) ∧
      st'.data.df = false ∧ (∃ σ', RtX c X Lr σ' keep st'.data) ∧
      ∀ a, InRange c.res 296 a ∨ InRange c.vec 24 a ∨ R a ∨ InRegions keep a →
        st'.data.dmem.get? a = d1.dmem.get? a) st := by
  have hP : PX c X R Lr g0 d1 keep g st.data := hA.p
  obtain ⟨σ', hrt⟩ := hP.rt
  have hW : writesWithin wRet.S0 lim0 = true := by
    have h := ok_ret
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  refine At2.walk hp hA wRet ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hm : Match (ret.envAt k g st.data) wRet.S0 st'.data := hm
  obtain ⟨h1, h2, h3, h4⟩ := At2.exit hA hm hpc ok_ret
  have hfr : ∀ a, InLim (ret.envAt k g st.data) lim0 a → scratchRet c.m0 (c.S + frameSize) a := by
    rintro a ⟨q, hq, b, sz, hb, q1, q2⟩
    rw [lim0, List.mem_singleton] at hq
    subst hq
    rw [env_region0 (more := []) (List.append_nil _).symm, Option.some.injEq, Prod.mk.injEq,
      (hA.fixed.base_eq.trans rfl : g 17 = c.fr.base)] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
    refine he.ok.frame_scratch ?_
    show InRange c.fr.base (frameSize + 8) a
    rw [inRange_iff hfn]
    dsimp only at q1 q2
    exact ⟨q1, by omega⟩
  have hs := hm.sameOutside_within hA.wf hW
  have harea : ∀ {b : BitVec 64} {n : Nat}, c.fr.Area b n → ∀ a, InRange b n a →
      ¬InLim (ret.envAt k g st.data) lim0 a := fun {b n} ha a hin ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact not_frame he (more := []) (List.append_nil _).symm (hA.fixed.base_eq.trans rfl) ha hi
  refine .done _ ⟨h1, h2, h3, h4, hm.df.trans hP.df,
    ⟨σ', hrt.leaf he hX hA.kept (hm.kept_ro hA.wf) hs hfr⟩, fun a ha ↦ (hs a ?_).trans (hP.same a ?_)⟩
  · rcases ha with h | h | h | ⟨b, hb, h⟩
    · exact harea he.res a h
    · exact harea he.vec a h
    · exact fun hl ↦ (hX.read a h).2.1 (hfr a hl)
    · obtain ⟨i, hi, rfl⟩ := inRange_addr h
      exact fun hl ↦ src_off_stack he hX (hrt.src b hb i hi) (hfr _ hl)
  · rcases ha with h | h | h | h
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr h)))
    · exact .inr h

end

end ProverX64V3Clmul.Execute.ExecOnce
