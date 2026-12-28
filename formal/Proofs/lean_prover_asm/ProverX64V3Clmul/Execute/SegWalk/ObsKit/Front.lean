module

public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Cert
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Ends
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.HeapBase
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Tests
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.BitsBase

/-!
# A bit or limb handler's bits' base (x86-64)

The path a bit or limb handler shares from the cut that tests its bits' destination (the hint's
fields read, the machine stepped to `s0`) to its loop: a stack destination's run, or `heap_base`
(`heapBase_leaf`) and the hint read again; a fault (`OutOfMemory` past `MAX_CELLS`, or
`heap_base`'s) through the shared `ExecError::new` to the error exit. Each handler names its own
cuts and walks; the lemmas here take them as hypotheses:

- `JumpWalk`, `CallWalk`: a walk from a cut with one leaf, a jump or a call;
- `ErrPath`: the bits' fault's cuts (`errB`, back from `ExecError::new` at `afterErrB`, the exit
  `exitErrB`) and their edges' checks;
- `bitsTag`, `bitsOff`: the destination's tag and offset as the hint stores them;
- `σOom`, `σHBF`, `σBR`: the new ghost `49` to the bits' fault and back from `heap_base`;
- `errB_run`, `errB_done`: from `errB`, the error exit, the handler's end (`Done`) with the model's
  fault;
- `afterHB_runL`, `afterHB_run`: back from `heap_base`: its fault or the run past `MAX_CELLS` to `errB`, else the
  hint read again with the heap's base (ghost `49`);
- `bits_run`: from the destination's tests, a stack run past `MAX_CELLS` or the heap pointer's cell
  past it to `errB`; a stack run to its targets; `heap_base`'s call;
- `hint_mapped`, `rs_none`, `oom49`, `trunc_ofNat`: the small facts the handlers' steps share.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (cut_rs PCtx Gh PF LPre Shape KeptG rs regions_rs
  hintF_leaf lookup_none at2_withP)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (kept)
open ProverAsm.Model.Execute (Fault maxCells bitsBaseS heapBaseS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)

@[expose] public section

/-- The bits' destination's tag (`0` stack, `1` heap) and offset, as the hint stores them. -/
def bitsTag : Exec.BitsDest → Nat
  | .stack _ => 0
  | .heap _ => 1

def bitsOff : Exec.BitsDest → Nat
  | .stack b => b
  | .heap p => p

/-- `OutOfMemory`'s tag (`6`) to the bits' fault (ghost `49`). -/
def σOom : List (Nat × Sym) := [(49, .lit 6)]

/-- `heap_base`'s fault's tag to the bits' fault: the low `u32` of its result's word (ghost
`27`). -/
def σHBF : List (Nat × Sym) := [(49, .un (.bytes 0 4) .W64 (.var 27))]

/-- To the hint read again after `heap_base`: the heap's base, the high `u32` of its result's
word. -/
def σBR : List (Nat × Sym) := [(49, .un (.bytes 4 4) .W64 (.var 27))]

/-- **A walk from `A` with one leaf, a jump to `i`**, under the state `S`, the run's bytes `A`'s regions. -/
def JumpWalk [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (A : Cut2) (S : SState) (i : Nat) : Prop :=
  ∀ {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {R : MachineState → Prop}, At2 k c.m0 8 (Out c) NoH A P g st →
    A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g →
    (∀ st', Match (A.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + i) →
      Eventually ρ.tr R st') →
    Eventually ρ.tr R st

/-- **A walk from `A` with one leaf, a call of `l`** returning to `i`, under the state `S`, the run's bytes `A`'s regions. -/
def CallWalk [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (A : Cut2) (S : SState) (l : Label) (i : Nat) : Prop :=
  ∀ {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {R : MachineState → Prop}, At2 k c.m0 8 (Out c) NoH A P g st →
    A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g →
    (∀ st', Match (A.envAt k g st.data) S st'.data →
      Stop.Ok (A.envAt k g st.data) k st' (.call l i) → Eventually ρ.tr R st') →
    Eventually ρ.tr R st

/-- **The bits' fault's path**: from `A` (over the frame and the segment, the fault's tag the low
`u32` of ghost `49`) the shared `ExecError::new` (state `SA`, the frame bytes `lim`), back at `B`,
then a jump (state `SB`) to the error exit `E`, whose dirty ranges are the handler's writes. -/
structure ErrPath (A B E : Cut2) (SA SB : SState) (lim : List (Nat × Nat × Nat))
    (fwRs : List (Nat × Nat)) : Prop where
  ars : A.rs = rs
  ab : A.born = []
  arsp : A.S.reg .rsp = some (.ptr 0 8)
  call : callOk2 [] [] errRes A B 2 SA lim errClim [] = true
  within : writesWithin SA lim = true
  limF : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2808
  cov : (A.dirty ++ lim ++ errClim).all (covered [] (exOf [] errRes) A B) = true
  rsp : SA.reg .rsp = some (.ptr 0 0)
  rdi : SA.reg .rdi = some (.ptr 0 200)
  rcx : SA.reg .rcx = some (.ptr 0 536)
  rsi : SA.reg .rsi = some (.var 56)
  tag : ∀ i < 4, findWrite 0 (536 + i) SA.mem = some (.un .trunc .W32 (.var 49), i)
  brs : B.rs = rs
  bal : B.aliases = []
  bbd : B.bounds = []
  exit : edgeOk2 [] B E 2 SB [] = true
  exitCov : B.dirty.all (covered [] [] B E) = true
  ers : E.rs = rs
  eal : E.aliases = []
  ebd : E.bounds = []
  ersp : E.S.reg .rsp = some (.ptr 0 8)
  e15 : E.S.reg .r15 = some (.var 15)
  dirty : DirtyIn E.dirty fwRs = true

end

/-! ## Small facts -/

public section

/-- A ghost's low half, a `u32` below `2^32`. -/
theorem trunc_ofNat [Kraken.Labels] {env : Env} {s : Sym} {b : Nat}
    (h : s.eval env = BitVec.ofNat 64 b) (hb : b < 2 ^ 32) :
    (Sym.un .trunc .W32 s).eval env = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (s.eval env)).toNat = _
  rw [trunc_toNat, h, toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt hb

variable [Host] {k : Nat}

/-- `OutOfMemory`'s tag, ghost `49` at `errB` from a leaf that sets it to `6`. -/
theorem oom49 {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} :
    (gOf σOom (A.envAt k g d) 49).toNat % 2 ^ 32 = 6 := rfl

/-- Past `σBR`, a ghost other than `49` is as it was. -/
theorem gOf_σBR {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {j : Nat} (hj : j ≠ 49) :
    gOf σBR (A.envAt k g d) j = g j :=
  gOf_nk (by
    have h : (j == 49) = false := by simpa using hj
    simp [σBR, List.lookup, h])

/-- **The hint's bytes are data memory** at a cut that re-opened its first `nh` bytes. -/
theorem hint_mapped {c : HCtx} (H : HandlerPre c) {B : Cut2} {nh : Nat}
    (hrs : B.rs = rs ++ [(50, nh)]) {g : Nat → BitVec 64} (hq : g 50 = c.q) {d : MachineData}
    (hnh : nh ≤ hintBytes := by decide) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[r]? = some (b, n) → 2 ≤ r →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro r b n hb hr i hi
  rw [regions_rs (k := k) hrs] at hb
  rcases r with _ | _ | _ | r
  · omega
  · omega
  · simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hq]
    exact H.hint.mapped i (by simp only [hintBytes] at hnh ⊢; omega)
  · simp at hb

/-- A cut over the frame and the segment alone: no region past the segment. -/
theorem rs_none {c : HCtx} {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[r]? = some (b, n) → 2 ≤ r →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro r b n hb hr
  rw [regions_rs (k := k) (B := B) (rest := []) (by rw [hrs, List.append_nil]),
    List.getElem?_eq_none (by simp; omega)] at hb
  cases hb

/-! ## The bits' fault -/

variable {c : HCtx} {t : Nat} {fs : List (Nat × Nat × Nat)} {fr : List (Nat × Nat)}
  {fwRs : List (Nat × Nat)} {A B E : Cut2} {SA SB : SState} {lim : List (Nat × Nat × Nat)}

local notation "XX" => X c t fs

/-- **From `errB`**, the fault's tag `tag` the low `u32` of ghost `49`, the machine stepped to
`s'`: the shared `ExecError::new`, then the error exit, or a stop entry. -/
theorem errB_run {ρ : RunCfg} (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c) (hE : ExecErrorNewE ρ c.rt c.S) (HP : PieceCore c) (L : LPre XX fr [])
    (EP : ErrPath A B E SA SB lim fwRs) (wA : CallWalk ρ k c A SA execErrorNewLabel B.i)
    (wB : JumpWalk ρ k c B SB E.i) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hso : s'.seg.own = c.s.seg.own) {tag : Nat} (htag : tag < 2 ^ 32) (h5 : tag ≠ 5)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH A
      (fun g m ↦ PF XX fr s' Q g m ∧ (g 49).toNat % 2 ^ 32 = tag) g st) :
    Eventually ρ.tr (fun st' ↦ (st'.pc = Host.addrOf (k + E.i) ∧
      ErrOut c (PutEach.frameW c fwRs) kept s' (ErrStored c tag) st'.data) ∨ ρ.Stp st') st := by
  obtain ⟨hP, h49⟩ := hA.p
  refine wA hA (cut_rs (X := XX) hR hI EP.ars hP.1.base hP.1.sa _) fun st1 hm hpc ↦ ?_
  refine (err_leafG (os := []) (tag := tag) hR hF hI hE HP L.frIn (A := A) (B := B) (restA := [])
    (by rw [EP.ars, List.append_nil]) EP.ab EP.arsp hA hP hso (rs_none EP.ars)
    (ogh hP.1).prog hm hpc EP.call EP.within EP.limF EP.cov EP.rsp EP.rdi EP.rcx EP.rsi EP.tag ?_
    htag h5 EP.brs EP.bal (by rw [EP.bbd]; rfl) (by decide)).bindR fun st2 h2 ↦ ?_
  · show (UnOp.apply .trunc .W32 (g 49)).toNat % 2 ^ 32 = tag
    rw [trunc_toNat, Nat.mod_mod]
    exact h49
  rcases h2 with h2 | h2
  · exact wB h2 (cut_rs (X := XX) hR hI EP.brs h2.p.1.1 h2.p.1.2 _) fun st3 hm3 hpc3 ↦ .done _ (.inl ⟨hpc3, (err_exit (fwRs := fwRs) (A := B) (E := E)
      L.toHFrame h2 hm3 hpc3 EP.exit EP.exitCov EP.ers EP.eal EP.ebd EP.ersp EP.e15 EP.dirty).2⟩)
  · exact .done _ (.inr h2)

/-- **A bits' fault as the handler's end**, the error exit `E` one of `PutEach.errExits` other
than 9593: the model's fault, the machine with `c.s`'s rows. -/
theorem errB_done {ρ : RunCfg} (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c) (hE : ExecErrorNewE ρ c.rt c.S) (HP : PieceCore c) (L : LPre XX fr [])
    (EP : ErrPath A B E SA SB lim fwRs) (wA : CallWalk ρ k c A SA execErrorNewLabel B.i)
    (wB : JumpWalk ρ k c B SB E.i) (hEx : E.i ∈ PutEach.errExits) (h93 : E.i ≠ 9593)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} (hso : s'.seg.own = c.s.seg.own)
    (hrows : s'.seg.rows = c.s.seg.rows) {res : Except Fault (SegMem GPow)} {f : Fault}
    (hres : res = .error f) {tag : Nat} (htag : tag < 2 ^ 32) (h5 : tag ≠ 5)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH A
      (fun g m ↦ PF XX fr s' Q g m ∧ (g 49).toNat % 2 ^ 32 = tag) g st) :
    Eventually ρ.tr (Done ρ k c (PutEach.frameW c fwRs) res) st :=
  (errB_run hR hF hI hE HP L EP wA wB hso htag h5 hA).monoR fun _ h ↦ h.elim
    (fun h ↦ err_done hEx h93 h.1 hres hrows h.2) fun h ↦ .inr (.inr h)

/-! ## `heap_base`'s return -/

/-- **Back from `heap_base`** (`C`) of the pointer's cell `fp + p`, below `MAX_CELLS`, on the
machine `s0` (`c.s`'s own ranges and rows), the leaf's ghosts `RR` (none of them `49`): the error
exit on its fault or the run past `MAX_CELLS` (`errB`, `A`), else the hint read again (`D`) with
the heap's base in ghost `49` (`kRe`). The run's end tests `nbits` in ghost `35`. The edges to
`errB` and `D` may write the piece's frame ranges `lim0`, `lim1`, `lim2`; the walk's run test `rC`
is `runHC 35`'s where ghost 35 is `nbits` (`hrC`). -/
theorem afterHB_runL {ρ : RunCfg} (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c) (hE : ExecErrorNewE ρ c.rt c.S) (H : HandlerPre c) (L : LPre XX fr [])
    (EP : ErrPath A B E SA SB lim fwRs) (wA : CallWalk ρ k c A SA execErrorNewLabel B.i)
    (wB : JumpWalk ρ k c B SB E.i) (hEx : E.i ∈ PutEach.errExits) (h93 : E.i ≠ 9593)
    {C D : Cut2} (hCrs : C.rs = rs) (hCrsp : C.S.reg .rsp = some (.ptr 0 8))
    (SA' : Shape A [] []) (hAal : A.aliases = [])
    (SD : Shape D [(50, 24)] []) (hDal : D.aliases = [(.var 50, 2, 0)]) (hDb : D.born = [])
    {S0 S1 S2 : SState} {lim0 : List (Nat × Nat × Nat)}
    (ok0 : edgeOk2 σHBF C A 2 S0 lim0 = true)
    (cov0 : (C.dirty ++ lim0).all (covered σHBF [] C A) = true)
    (lim0F : ∀ q ∈ lim0, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    {lim1 lim2 : List (Nat × Nat × Nat)}
    (ok1 : edgeOk2 σOom C A 2 S1 lim1 = true)
    (cov1 : (C.dirty ++ lim1).all (covered σOom [] C A) = true)
    (lim1F : ∀ q ∈ lim1, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    (ok2 : edgeOk2 σBR C D 2 S2 lim2 = true)
    (cov2 : (C.dirty ++ lim2).all (covered σBR [] C D) = true)
    (lim2F : ∀ q ∈ lim2, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    {rC : SBool}
    (wC : ∀ {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
      {st : MachineState} {R : MachineState → Prop}, At2 k c.m0 8 (Out c) NoH C P g st →
    C.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g →
      (∀ st', Match (C.envAt k g st.data) S0 st'.data → nicheC.eval (C.envAt k g st.data) = true →
        st'.pc = Host.addrOf (k + A.i) → Eventually ρ.tr R st') →
      (∀ st', Match (C.envAt k g st.data) S1 st'.data →
        rC.eval (C.envAt k g st.data) = true →
        nicheC.eval (C.envAt k g st.data) = false → st'.pc = Host.addrOf (k + A.i) →
        Eventually ρ.tr R st') →
      (∀ st', Match (C.envAt k g st.data) S2 st'.data →
        rC.eval (C.envAt k g st.data) = false →
        nicheC.eval (C.envAt k g st.data) = false → st'.pc = Host.addrOf (k + D.i) →
        Eventually ρ.tr R st') →
      Eventually ρ.tr R st)
    {res : Except Fault (SegMem GPow)} {Rf : MachineState → Prop}
    (hDone : ∀ st, Done ρ k c (PutEach.frameW c fwRs) res st → Rf st)
    {p nbits : Nat} (hp : c.fp + p < maxCells) (hnb : nbits < 2 ^ 32)
    (hrC : ∀ (g : Nat → BitVec 64) (d : MachineData), g 35 = BitVec.ofNat 64 nbits →
      rC.eval (C.envAt k g d) = (runHC 35).eval (C.envAt k g d)) {s0 : SegMem GPow}
    (hso0 : s0.seg.own = c.s.seg.own) (hrows0 : s0.seg.rows = c.s.seg.rows)
    (hres : ∀ f, bitsBaseS (M := SegMem GPow) c.fp (.heap p) nbits s0 = .error f →
      res = .error f)
    {RR : (Nat → BitVec 64) → Prop}
    (hRR : ∀ g g' : Nat → BitVec 64, (∀ j, j ≠ 49 → g' j = g j) → RR g → RR g')
    (kRe : ∀ (b : Nat) (s'' : SegMem GPow) (g' : Nat → BitVec 64) (st' : MachineState),
      bitsBaseS (M := SegMem GPow) c.fp (.heap p) nbits s0 = .ok (b, s'') →
      s''.seg.own = c.s.seg.own → s''.seg.rows = c.s.seg.rows → b + nbits ≤ maxCells →
      At2 k c.m0 8 (Out c) NoH D (fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧ RR g ∧
        g 49 = BitVec.ofNat 64 b) g' st' → Eventually ρ.tr Rf st')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH C (fun g m ↦
      PHB XX fr s0 (c.fp + p) g m ∧ RR g ∧ g 35 = BitVec.ofNat 64 nbits) g st) :
    Eventually ρ.tr Rf st := by
  obtain ⟨hPHB, hRg, h35⟩ := hA.p
  have toErr : ∀ {s'' : SegMem GPow} {f : Fault} {tag : Nat} {g' : Nat → BitVec 64}
      {st' : MachineState}, s''.seg.own = c.s.seg.own → s''.seg.rows = c.s.seg.rows →
      bitsBaseS (M := SegMem GPow) c.fp (.heap p) nbits s0 = .error f → tag < 2 ^ 32 → tag ≠ 5 →
      At2 k c.m0 8 (Out c) NoH A (fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧
        (g 49).toNat % 2 ^ 32 = tag) g' st' → Eventually ρ.tr Rf st' :=
    fun hown hrows hb ht h5 hB ↦ (errB_done hR hF hI hE H.toPieceCore L EP wA wB hEx h93 hown hrows
      (hres _ hb) ht h5 hB).monoR fun _ h ↦ hDone _ h
  unfold PHB at hPHB
  cases hhb : heapBaseS (M := SegMem GPow) (c.fp + p) s0 with
  | ok q =>
    obtain ⟨b, s''⟩ := q
    rw [hhb] at hPHB
    obtain ⟨hPF, h27, h27b, -⟩ := hPHB
    have hown : s''.seg.own = c.s.seg.own := (heapBase_own hhb).trans hso0
    have hrows : s''.seg.rows = c.s.seg.rows := (heapBase_rows hhb).trans hrows0
    have hb : b < 2 ^ 32 := by have := (g 27).isLt; rw [← h27b]; omega
    have hA' := at2_withP (P' := fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧ RR g ∧
      g 35 = BitVec.ofNat 64 nbits) hA ⟨hPF, hRg, h35⟩
    have hniche : nicheC.eval (C.envAt k g st.data) = false := by
      rw [nicheC_eval h27]; simp
    have hrun := (hrC g st.data h35).trans
      (runHC_eval (j := 35) (env := C.envAt k g st.data) h27b h35 hb hnb)
    refine wC hA (cut_rs (X := XX) hR hI hCrs hPF.1.base hPF.1.sa _) (fun _ _ h _ ↦ ?_) (fun st' hm h _ hpc ↦ ?_) fun st' hm h _ hpc ↦ ?_
    · rw [hniche] at h
      cases h
    · -- The run past `MAX_CELLS`: `errB`, `OutOfMemory`.
      rw [hrun] at h
      exact toErr hown hrows (bits_heap_run_err hp hhb (of_decide_eq_true h)) (by decide)
        (by decide) (frame_edge (B := A) (σ := σOom) (P' := fun g m ↦
          PF XX fr s'' (fun _ ↦ True) g m ∧ (g 49).toNat % 2 ^ 32 = 6) L
          (by rw [hCrs, List.append_nil]) hCrsp SA' hAal hA' (fun h ↦ h.1) hown
          (lookup_none (ks := [49]) rfl (by decide)) ok1 cov1
          lim1F hm hpc fun h ↦ ⟨h, oom49⟩)
    · -- The hint again.
      rw [hrun] at h
      have hbb : b + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h)
      have ho := ogh hPF.1
      have h49 : gOf σBR (C.envAt k g st.data) 49 = BitVec.ofNat 64 b := by
        show (Sym.un (.bytes 4 4) .W64 (.var 27)).eval (C.envAt k g st.data) = _
        rw [bytes_eval]
        show BitVec.ofNat 64 ((g 27).toNat / 2 ^ (8 * 4) % 2 ^ 32) = _
        rw [show (8 : Nat) * 4 = 32 from rfl, h27b, Nat.mod_eq_of_lt hb]
      exact kRe b s'' _ _ (bits_heap_ok hp hhb hbb) hown hrows hbb
        (hintF_leaf (B := D) (σ := σBR) (j := 50) (n := 24) (P' := fun g m ↦
          PF XX fr s'' (fun _ ↦ True) g m ∧ RR g ∧ g 49 = BitVec.ofNat 64 b)
          L H (by rw [hCrs, List.append_nil]) hCrsp SD (by decide) hDal hDb hA' (fun h ↦ h.1)
          hown (lookup_none (ks := [49]) rfl (by decide))
          (by rw [gOf_σBR (by decide)]; exact ho.q) ok2 cov2
          lim2F hm hpc fun h ↦ ⟨h, hRR g _ (fun j hj ↦ gOf_σBR hj) hRg, h49⟩)
  | error f =>
    rw [hhb] at hPHB
    obtain ⟨s'', hrows1, hown1, hPF, tg, ht, ht23⟩ := hPHB
    have hown : s''.seg.own = c.s.seg.own := hown1.trans hso0
    have hrows : s''.seg.rows = c.s.seg.rows := hrows1.trans hrows0
    have hA' := at2_withP (P' := PF XX fr s'' (fun _ ↦ True)) hA hPF
    have hniche : nicheC.eval (C.envAt k g st.data) = true := by
      rw [nicheC_eval ht]; rcases ht23 with rfl | rfl <;> decide
    refine wC hA (cut_rs (X := XX) hR hI hCrs hPF.1.base hPF.1.sa _) (fun st' hm _ hpc ↦ ?_) (fun _ _ _ h _ ↦ ?_) fun _ _ _ h _ ↦ ?_
    · -- `heap_base`'s fault: `errB`, its tag.
      have h49 : (gOf σHBF (C.envAt k g st.data) 49).toNat % 2 ^ 32 = tg := by
        show ((Sym.un (.bytes 0 4) .W64 (.var 27)).eval (C.envAt k g st.data)).toNat %
          2 ^ 32 = tg
        rw [bytes_eval]
        show (BitVec.ofNat 64 ((g 27).toNat / 2 ^ (8 * 0) % 2 ^ 32)).toNat % 2 ^ 32 = tg
        rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, ht,
          toNat_ofNat_lt (by rcases ht23 with rfl | rfl <;> decide)]
        rcases ht23 with rfl | rfl <;> decide
      exact toErr hown hrows (bits_heap_err hp hhb) (by rcases ht23 with rfl | rfl <;> decide)
        (by rcases ht23 with rfl | rfl <;> decide) (frame_edge (B := A) (σ := σHBF)
          (P' := fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧ (g 49).toNat % 2 ^ 32 = tg) L
          (by rw [hCrs, List.append_nil]) hCrsp SA' hAal hA' id hown
          (lookup_none (ks := [49]) rfl (by decide)) ok0 cov0 lim0F hm hpc fun h ↦ ⟨h, h49⟩)
    · rw [hniche] at h
      cases h
    · rw [hniche] at h
      cases h

/-- **Back from `heap_base`**: `afterHB_runL` with no frame writes on the run's edges. -/
theorem afterHB_run {ρ : RunCfg} (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c) (hE : ExecErrorNewE ρ c.rt c.S) (H : HandlerPre c) (L : LPre XX fr [])
    (EP : ErrPath A B E SA SB lim fwRs) (wA : CallWalk ρ k c A SA execErrorNewLabel B.i)
    (wB : JumpWalk ρ k c B SB E.i) (hEx : E.i ∈ PutEach.errExits) (h93 : E.i ≠ 9593)
    {C D : Cut2} (hCrs : C.rs = rs) (hCrsp : C.S.reg .rsp = some (.ptr 0 8))
    (SA' : Shape A [] []) (hAal : A.aliases = [])
    (SD : Shape D [(50, 24)] []) (hDal : D.aliases = [(.var 50, 2, 0)]) (hDb : D.born = [])
    {S0 S1 S2 : SState} {lim0 : List (Nat × Nat × Nat)}
    (ok0 : edgeOk2 σHBF C A 2 S0 lim0 = true)
    (cov0 : (C.dirty ++ lim0).all (covered σHBF [] C A) = true)
    (lim0F : ∀ q ∈ lim0, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    (ok1 : edgeOk2 σOom C A 2 S1 [] = true) (cov1 : C.dirty.all (covered σOom [] C A) = true)
    (ok2 : edgeOk2 σBR C D 2 S2 [] = true) (cov2 : C.dirty.all (covered σBR [] C D) = true)
    (wC : ∀ {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
      {st : MachineState} {R : MachineState → Prop}, At2 k c.m0 8 (Out c) NoH C P g st →
    C.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g →
      (∀ st', Match (C.envAt k g st.data) S0 st'.data → nicheC.eval (C.envAt k g st.data) = true →
        st'.pc = Host.addrOf (k + A.i) → Eventually ρ.tr R st') →
      (∀ st', Match (C.envAt k g st.data) S1 st'.data →
        (runHC 35).eval (C.envAt k g st.data) = true →
        nicheC.eval (C.envAt k g st.data) = false → st'.pc = Host.addrOf (k + A.i) →
        Eventually ρ.tr R st') →
      (∀ st', Match (C.envAt k g st.data) S2 st'.data →
        (runHC 35).eval (C.envAt k g st.data) = false →
        nicheC.eval (C.envAt k g st.data) = false → st'.pc = Host.addrOf (k + D.i) →
        Eventually ρ.tr R st') →
      Eventually ρ.tr R st)
    {res : Except Fault (SegMem GPow)} {Rf : MachineState → Prop}
    (hDone : ∀ st, Done ρ k c (PutEach.frameW c fwRs) res st → Rf st)
    {p nbits : Nat} (hp : c.fp + p < maxCells) (hnb : nbits < 2 ^ 32) {s0 : SegMem GPow}
    (hso0 : s0.seg.own = c.s.seg.own) (hrows0 : s0.seg.rows = c.s.seg.rows)
    (hres : ∀ f, bitsBaseS (M := SegMem GPow) c.fp (.heap p) nbits s0 = .error f →
      res = .error f)
    {RR : (Nat → BitVec 64) → Prop}
    (hRR : ∀ g g' : Nat → BitVec 64, (∀ j, j ≠ 49 → g' j = g j) → RR g → RR g')
    (kRe : ∀ (b : Nat) (s'' : SegMem GPow) (g' : Nat → BitVec 64) (st' : MachineState),
      bitsBaseS (M := SegMem GPow) c.fp (.heap p) nbits s0 = .ok (b, s'') →
      s''.seg.own = c.s.seg.own → s''.seg.rows = c.s.seg.rows → b + nbits ≤ maxCells →
      At2 k c.m0 8 (Out c) NoH D (fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧ RR g ∧
        g 49 = BitVec.ofNat 64 b) g' st' → Eventually ρ.tr Rf st')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH C (fun g m ↦
      PHB XX fr s0 (c.fp + p) g m ∧ RR g ∧ g 35 = BitVec.ofNat 64 nbits) g st) :
    Eventually ρ.tr Rf st :=
  afterHB_runL hR hF hI hE H L EP wA wB hEx h93 hCrs hCrsp SA' hAal SD hDal hDb ok0 cov0 lim0F ok1
    (by rw [List.append_nil]; exact cov1) (fun _ h ↦ by cases h) ok2
    (by rw [List.append_nil]; exact cov2) (fun _ h ↦ by cases h) wC hDone hp hnb
    (fun _ _ _ ↦ rfl) hso0 hrows0 hres hRR kRe hA

/-! ## The destination's tests -/

/-- **From the destination's tests** at `A0` (the hint's fields' values `tC`, `rC`, `zC`, `cC`:
the tag not `heap`, the stack run past `MAX_CELLS`, `nbits = 0`, the heap pointer's cell past
`MAX_CELLS`), the machine `s0`: a run past `MAX_CELLS` or the cell past it to `errB` (`A`,
`OutOfMemory`, the edges writing the piece's frame ranges `lim0`, `lim3`); a stack run to `kZero`
(`nbits = 0`) or `kRun`; the heap's `heap_base` call to `kHB`. -/
theorem bits_run {ρ : RunCfg} (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c) (hE : ExecErrorNewE ρ c.rt c.S) (H : HandlerPre c) (L : LPre XX fr [])
    (EP : ErrPath A B E SA SB lim fwRs) (wA : CallWalk ρ k c A SA execErrorNewLabel B.i)
    (wB : JumpWalk ρ k c B SB E.i) (hEx : E.i ∈ PutEach.errExits) (h93 : E.i ≠ 9593)
    (SA' : Shape A [] []) (hAal : A.aliases = [])
    {A0 : Cut2} {restA : List (Nat × Nat)} (hA0rs : A0.rs = rs ++ restA)
    (hA0rsp : A0.S.reg .rsp = some (.ptr 0 8))
    {S0 S1 S2 S3 S4 : SState} {lim0 lim3 : List (Nat × Nat × Nat)}
    (ok0 : edgeOk2 σOom A0 A 2 S0 lim0 = true)
    (cov0 : (A0.dirty ++ lim0).all (covered σOom [] A0 A) = true)
    (lim0F : ∀ q ∈ lim0, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    (ok3 : edgeOk2 σOom A0 A 2 S3 lim3 = true)
    (cov3 : (A0.dirty ++ lim3).all (covered σOom [] A0 A) = true)
    (lim3F : ∀ q ∈ lim3, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    {Z Hd C : Cut2} {tC rC zC cC : SBool}
    (wA0 : ∀ {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
      {st : MachineState} {R : MachineState → Prop}, At2 k c.m0 8 (Out c) NoH A0 P g st →
    A0.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g →
      (∀ st', Match (A0.envAt k g st.data) S0 st'.data → rC.eval (A0.envAt k g st.data) = true →
        tC.eval (A0.envAt k g st.data) = true → st'.pc = Host.addrOf (k + A.i) →
        Eventually ρ.tr R st') →
      (∀ st', Match (A0.envAt k g st.data) S1 st'.data → zC.eval (A0.envAt k g st.data) = true →
        rC.eval (A0.envAt k g st.data) = false → tC.eval (A0.envAt k g st.data) = true →
        st'.pc = Host.addrOf (k + Z.i) → Eventually ρ.tr R st') →
      (∀ st', Match (A0.envAt k g st.data) S2 st'.data → zC.eval (A0.envAt k g st.data) = false →
        rC.eval (A0.envAt k g st.data) = false → tC.eval (A0.envAt k g st.data) = true →
        st'.pc = Host.addrOf (k + Hd.i) → Eventually ρ.tr R st') →
      (∀ st', Match (A0.envAt k g st.data) S3 st'.data → cC.eval (A0.envAt k g st.data) = true →
        tC.eval (A0.envAt k g st.data) = false → st'.pc = Host.addrOf (k + A.i) →
        Eventually ρ.tr R st') →
      (∀ st', Match (A0.envAt k g st.data) S4 st'.data → cC.eval (A0.envAt k g st.data) = false →
        tC.eval (A0.envAt k g st.data) = false →
        Stop.Ok (A0.envAt k g st.data) k st' (.call heapBaseLabel C.i) →
        Eventually ρ.tr R st') →
      Eventually ρ.tr R st)
    {res : Except Fault (SegMem GPow)} {Rf : MachineState → Prop}
    (hDone : ∀ st, Done ρ k c (PutEach.frameW c fwRs) res st → Rf st)
    {bits : Exec.BitsDest} {nbits : Nat} {s0 : SegMem GPow}
    (hso0 : s0.seg.own = c.s.seg.own) (hrows0 : s0.seg.rows = c.s.seg.rows)
    (hres : ∀ f, bitsBaseS (M := SegMem GPow) c.fp bits nbits s0 = .error f → res = .error f)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH A0 P0 g st) (hIn : A0.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g)
    (hPF : P0 g st.data → PF XX fr s0 (fun _ ↦ True) g st.data)
    (htag : tC.eval (A0.envAt k g st.data) = !decide (bitsTag bits = 1))
    (hrun : rC.eval (A0.envAt k g st.data) = decide (maxCells < c.fp + bitsOff bits + nbits))
    (hzero : zC.eval (A0.envAt k g st.data) = decide (nbits = 0))
    (hcell : cC.eval (A0.envAt k g st.data) = !decide (c.fp + bitsOff bits < maxCells))
    (kZero : ∀ b, bits = .stack b → nbits = 0 → c.fp + b + nbits ≤ maxCells → ∀ st',
      Match (A0.envAt k g st.data) S1 st'.data → st'.pc = Host.addrOf (k + Z.i) →
      Eventually ρ.tr Rf st')
    (kRun : ∀ b, bits = .stack b → 0 < nbits → c.fp + b + nbits ≤ maxCells → ∀ st',
      Match (A0.envAt k g st.data) S2 st'.data → st'.pc = Host.addrOf (k + Hd.i) →
      Eventually ρ.tr Rf st')
    (kHB : ∀ q, bits = .heap q → c.fp + q < maxCells → ∀ st',
      Match (A0.envAt k g st.data) S4 st'.data →
      Stop.Ok (A0.envAt k g st.data) k st' (.call heapBaseLabel C.i) →
      Eventually ρ.tr Rf st') :
    Eventually ρ.tr Rf st := by
  have toErr : ∀ {f : Fault}, bitsBaseS (M := SegMem GPow) c.fp bits nbits s0 = .error f →
      ∀ {S : SState} {lim' : List (Nat × Nat × Nat)} {st' : MachineState},
      edgeOk2 σOom A0 A 2 S lim' = true → (A0.dirty ++ lim').all (covered σOom [] A0 A) = true →
      (∀ q ∈ lim', q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr) →
      Match (A0.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + A.i) →
      Eventually ρ.tr Rf st' :=
    fun {f} hb {S lim' st'} hok hcov hlF hm hpc ↦ (errB_done hR hF hI hE H.toPieceCore L EP wA wB hEx h93
      hso0 hrows0 (hres f hb) (by decide) (by decide) (frame_edge (B := A) (σ := σOom)
        (P' := fun g m ↦ PF XX fr s0 (fun _ ↦ True) g m ∧ (g 49).toNat % 2 ^ 32 = 6) L hA0rs
        hA0rsp SA' hAal hA hPF hso0 (lookup_none (ks := [49]) rfl (by decide)) hok hcov hlF hm
        hpc fun h ↦ ⟨h, oom49⟩)).monoR fun _ h ↦ hDone _ h
  have stack_of : tC.eval (A0.envAt k g st.data) = true → ∃ b, bits = .stack b := fun h ↦ by
    rw [htag] at h
    cases bits with
    | stack b => exact ⟨b, rfl⟩
    | heap q => exact absurd h (by simp [bitsTag])
  have heap_of : tC.eval (A0.envAt k g st.data) = false → ∃ q, bits = .heap q := fun h ↦ by
    rw [htag] at h
    cases bits with
    | stack b => exact absurd h (by simp [bitsTag])
    | heap q => exact ⟨q, rfl⟩
  refine wA0 hA hIn (fun st' hm hr ht hpc ↦ ?_) (fun st' hm hz hr ht hpc ↦ ?_)
    (fun st' hm hz hr ht hpc ↦ ?_) (fun st' hm hc ht hpc ↦ ?_) fun st' hm hc ht hpc ↦ ?_
  · -- A stack run past `MAX_CELLS`.
    obtain ⟨b, hb⟩ := stack_of ht
    rw [hrun, hb] at hr
    exact toErr (by rw [hb]; exact bits_stack_err (of_decide_eq_true hr)) ok0 cov0 lim0F hm hpc
  · -- `nbits = 0` on the stack.
    obtain ⟨b, hb⟩ := stack_of ht
    rw [hrun, hb] at hr
    rw [hzero] at hz
    exact kZero b hb (of_decide_eq_true hz) (Nat.le_of_not_lt (of_decide_eq_false hr)) st' hm hpc
  · -- The stack's run.
    obtain ⟨b, hb⟩ := stack_of ht
    rw [hrun, hb] at hr
    rw [hzero] at hz
    exact kRun b hb (Nat.pos_of_ne_zero (of_decide_eq_false hz))
      (Nat.le_of_not_lt (of_decide_eq_false hr)) st' hm hpc
  · -- The heap pointer's cell past `MAX_CELLS`.
    obtain ⟨q, hq⟩ := heap_of ht
    rw [hcell, hq] at hc
    have hge : maxCells ≤ c.fp + q := by
      simp only [bitsOff, Bool.not_eq_true'] at hc
      exact Nat.le_of_not_lt (of_decide_eq_false hc)
    exact toErr (by rw [hq]; exact bits_heap_cell_err hge) ok3 cov3 lim3F hm hpc
  · -- `heap_base`.
    obtain ⟨q, hq⟩ := heap_of ht
    rw [hcell, hq] at hc
    have hq' : c.fp + q < maxCells := by
      simp only [bitsOff, Bool.not_eq_false'] at hc
      exact of_decide_eq_true hc
    exact kHB q hq hq' st' hm hpc

end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
