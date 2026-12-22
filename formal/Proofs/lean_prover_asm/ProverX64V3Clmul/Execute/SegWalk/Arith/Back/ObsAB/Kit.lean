module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Eval
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Step
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the observes' cuts

The piece's cuts (`ObsAB.Cuts`) as `At2` over the entry's registers alone (`PC.m0`, the entry `m`
without its memory), no outer memory and the whole of memory as the heap part (`AnyH`): `At2`
then says only that the machine is the cut's state (`Match`, the environment well formed) and the
cut's facts `Q`. What memory the piece keeps is `Q`'s (`MulMid`, `Back.Step`), not the cuts'.

- `AtP`, `AtP.mk`, `AtP.next`: a cut, made from the machine; a leaf at the next cut;
- `entry_at`: the entries 6275 and 6287 are at the cuts `E1`, `E2`;
- `callEff`: a callee's effect on the cut's regions (`At2.call_result`), from its frame;
- `frame_kept`: a frame byte a step of the machine does not write is kept;
- `panic_leaf`: the bounds panic, a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- **The piece's context**: the handler's `OpCtx`, the cells, the model `s` at the piece's entry
`m`. -/
structure PC where
  c : OpCtx
  aa : Nat
  ab : Nat
  ac : Nat
  s : SegMem GPow
  m : MachineData

namespace PC

/-- The entry's registers without its memory: the cuts' reference machine. -/
def m0 (r : PC) : MachineData := { r.m with dmem := ∅ }

/-- **The ghosts every cut keeps**: the frame, the segment, the cells. -/
structure Gh (r : PC) (g : Nat → BitVec 64) : Prop where
  base : g 17 = r.c.R - 8#64
  sa : g 20 = r.c.sa
  aa : g 56 = BitVec.ofNat 64 r.aa
  ab : g 57 = BitVec.ofNat 64 r.ab

/-- **The entry's ghosts**: the fixed ones of `m0` with `fsz = 8`; the segment, the cells. -/
def gE [Kraken.Labels] (r : PC) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG r.m0 8 j
  else if j = 20 then r.c.sa else if j = 56 then BitVec.ofNat 64 r.aa
  else if j = 57 then BitVec.ofNat 64 r.ab else 0

/-- **The piece's precondition**: `ObsABSpec`'s. -/
structure Pre [Host] (r : PC) : Prop where
  op : OpPre r.c
  af : ArithFrame r.c
  pre : ObsAPre r.c r.aa r.ab r.ac r.s r.m

end PC

/-- The whole of memory, as the cuts' heap part. -/
def AnyH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ True

/-- **At the piece's cut `B`** with the facts `Q`. -/
abbrev AtP [Host] (k : Nat) (r : PC) (B : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k r.m0 8 (fun _ ↦ False) AnyH B Q g st

end

public section

variable [Host] {k : Nat} {r : PC}

namespace PC

omit [Host] in
theorem m0_get (r : PC) (p : BitVec 64) : r.m0.dmem.get? p = none := by
  simp [m0]

omit [Host] in
theorem rsp_m0 (r : PC) : rspOf r.m0 = rspOf r.m := rfl

end PC

variable {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState} {S : SState}

/-- **A cut from the machine**: at `B`'s directive, the ghosts fixed, the environment well formed,
the machine `B`'s state, the facts `Q`. -/
theorem AtP.mk (hpc : st.pc = Host.addrOf (k + B.i)) (hfx : Fixed r.m0 8 g)
    (hwf : (B.envAt k g st.data).WFRo) (hm : Match (B.envAt k g st.data) B.S st.data)
    (hQ : Q g st.data) : AtP k r B Q g st where
  pc := hpc
  fixed := hfx
  wf := hwf
  m := hm
  kept := fun p h ↦ by rw [r.m0_get] at h; cases h
  frame := fun _ h ↦ absurd (.inr (.inl trivial)) h
  outer := fun _ _ _ _ _ _ _ h ↦ h
  born := fun _ _ _ _ _ i _ ↦ .inr (r.m0_get _)
  p := hQ

/-- **A leaf at a cut**: the edge's check, `B`'s new regions data memory, not wrapping and apart
from the others, its aliases, no bounds; the facts `Q'`. -/
theorem AtP.next (hA : AtP k r A Q g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S lim = true)
    (hfr : ∀ q, p ≤ q → ∀ b n, (B.regions (gOf σ (A.envAt k g st.data)))[q]? = some (b, n) →
      Mapped st'.data.dmem b n ∧ NoWrap b n ∧
      ∀ q2 b2 n2, q2 ≠ q → (B.regions (gOf σ (A.envAt k g st.data)))[q2]? = some (b2, n2) →
        (q ∉ B.ro ∨ q2 ∉ B.ro) → Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = []) (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    AtP k r B Q' (gOf σ (A.envAt k g st.data)) st' :=
  At2.next hA hm hpc hok (fun q hq b n hb ↦ by
      obtain ⟨h1, h2, h3⟩ := hfr q hq b n hb
      exact ⟨h1, h2, h3, fun _ _ _ h ↦ h, fun _ _ _ ↦ .inr (r.m0_get _)⟩) hal
    (by intro q hq; rw [hbd] at hq; cases hq) (fun _ _ ↦ .inr trivial) hQ

omit [Host] in
/-- **A callee's effect on the cut's regions**: callee-saved registers and memory kept, every
byte of the cut's regions outside `clim` unchanged; `Rc` the bytes off the regions. -/
theorem callEff {E : Env} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}
    {clim : List (Nat × Nat × Nat)} {d1 d2 : MachineData} (hsv : Saved d1 d2)
    (hfr : ∀ a (q : Nat) (b : BitVec 64) (n : Nat), E.regions[q]? = some (b, n) → InRange b n a →
      ¬ InLim E clim a →
      d2.dmem.get? a = d1.dmem.get? a) :
    CallEff E (fun _ ↦ False) r.m0 B g' p clim
      (fun a ↦ ∀ (q : Nat) (b : BitVec 64) (n : Nat), E.regions[q]? = some (b, n) →
        ¬ InRange b n a) d1 d2 where
  frame a ha := by
    by_cases hc : ∀ (q : Nat) (b : BitVec 64) (n : Nat), E.regions[q]? = some (b, n) →
      ¬ InRange b n a
    · exact absurd (.inr (.inl hc)) ha
    · push Not at hc
      obtain ⟨q, b, n, hq, hin⟩ := hc
      exact hfr a q b n hq hin fun h ↦ ha (.inl h)
  rc _ _ := .inr (by unfold Unm; rw [r.m0_get]; rfl)
  apart q b n hq i hi h := h q b n hq (inRange_off0 hi)
  kept := hsv.2
  saved := hsv.1

/-! ## Memory -/

section
variable [Kraken.Labels] {rt : Runtime} {S' : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}
  {R : BitVec 64} {d0 : DataMem}

omit [Host] in
/-- **A frame byte a step does not write is kept.** -/
theorem frame_kept
    (hs : SegStep rt S' σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m')
    (H : SegHeld σ m.dmem sa h s pg pgt ga n gh tb)
    (hF : FrameOk σ d0 R sa h s pg pgt ga n gh tb) {p : BitVec 64}
    (hp : InRange (frameReg R).1 (frameReg R).2 p) (hmp : (m.dmem.get? p).isSome)
    (hW : ¬ W p) : m'.dmem.get? p = m.dmem.get? p := by
  have hnwTb : ∀ x, tb = some x → ∀ q ∈ x.blocks babyTable, NoWrap q.1 q.2 := fun x hx q hq ↦ by
    have ht := H.table
    rw [hx] at ht
    exact ht.2.2.2.2.2.2.2.2.1.1 q (List.mem_cons_of_mem _ hq)
  exact hs.byte_kept H hmp (hF.notOwned p ⟨_, List.mem_singleton_self _, hp⟩)
    (fun r' hr' hpr ↦ not_inRange_of_apart' hF.noWrap (H.disj.1 r' hr') (hF.seg r' hr') hp hpr)
    (not_inRange_of_apart' hF.noWrap H.table.2.1 (hF.table _ (List.mem_singleton_self _)).1 hp)
    (fun x hx ⟨q, hq, hpq⟩ ↦ not_inRange_of_apart' hF.noWrap (hnwTb x hx q hq)
      ((hF.table _ (List.mem_singleton_self _)).2 x hx q hq) hp hpq) hW

end

omit [Host] in
/-- A range `(q, lo, hi)` of a region at `b` that does not wrap: the bytes from `b + lo`. -/
theorem inLim_one {env : Env} {q lo hi : Nat} {b a : BitVec 64} {n : Nat}
    (hb : env.regions[q]? = some (b, n)) (hnw : NoWrap b n) (hlo : lo < hi) (hhi : hi ≤ n)
    (h : InLim env [(q, lo, hi)] a) : InRange (b + BitVec.ofNat 64 lo) (hi - lo) a := by
  obtain ⟨q', hq', b', n', hb', h1, h2⟩ := h
  simp only [List.mem_singleton] at hq'
  subst hq'
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Option.some.inj hb' |> Prod.mk.inj
  unfold NoWrap at hnw
  have e : (b + BitVec.ofNat 64 lo).toNat = b.toNat + lo := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e]
  dsimp only at h1 h2
  omega

omit [Host] in
/-- `InLim` of a list, range by range. -/
theorem inLim_cons {env : Env} {q : Nat × Nat × Nat} {l : List (Nat × Nat × Nat)} {a : BitVec 64}
    (h : InLim env (q :: l) a) : InLim env [q] a ∨ InLim env l a := by
  rw [show q :: l = [q] ++ l from rfl, inLim_append] at h
  exact h

/-! ## The entry -/

namespace PC

/-- The regions of a cut over the frame and the segment, then `more`. -/
theorem regions_mk {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = (g 17, 2808) :: (g 20, 272) :: more.map fun p ↦ (g p.1, p.2) := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rsFS]

/-- The regions of such a cut under the ghosts every cut keeps. -/
theorem regions_gh {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} :
    (B.envAt k g d).regions =
      (r.c.R - 8#64, 2808) :: (r.c.sa, 272) :: more.map fun p ↦ (g p.1, p.2) := by
  rw [regions_mk hrs, hg.base, hg.sa]

theorem base0 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} :
    (B.envAt k g d).base 0 = r.c.R - 8#64 :=
  Env.base_eq (by rw [regions_gh hrs hg]; rfl)

theorem base1 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} :
    (B.envAt k g d).base 1 = r.c.sa :=
  Env.base_eq (by rw [regions_gh hrs hg]; rfl)

theorem gE_gh (P : r.Pre) : r.Gh r.gE where
  base := by
    show fixedG r.m0 8 17 = _
    simp [fixedG, r.rsp_m0, P.pre.rsp]
  sa := rfl
  aa := rfl
  ab := rfl

theorem gE_fixed (P : r.Pre) : Fixed r.m0 8 r.gE where
  regs q := by
    have : q.idx < 18 := by cases q <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg r.m0 8 q
  ret := by simp [gE, fixedG]
  base := by
    have := (gE_gh P).base
    rw [this, r.rsp_m0, P.pre.rsp, BitVec.sub_add_cancel]

/-- The frame's region and the segment's: mapped, not wrapping, apart. -/
theorem fs_ok (P : r.Pre) :
    (Mapped r.m.dmem (r.c.R - 8#64) 2808 ∧ NoWrap (r.c.R - 8#64) 2808) ∧
      (Mapped r.m.dmem r.c.sa 272 ∧ NoWrap r.c.sa 272) ∧ Apart (r.c.R - 8#64) 2808 r.c.sa 272 := by
  obtain ⟨σ1, h1, tb1, -, -, hOn, hF, -, -⟩ := P.pre.step
  exact ⟨⟨hF.mapped, hF.noWrap⟩, ⟨hOn.held.mapped _ List.mem_cons_self,
    hOn.held.disj.1 _ List.mem_cons_self⟩, hF.seg _ List.mem_cons_self⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf (P : r.Pre) {B : Cut2} (hrs : B.rs = rsFS) {g : Nat → BitVec 64}
    (hg : r.Gh g) : (B.envAt k g r.m).WFRo := by
  have hreg := regions_gh (k := k) (B := B) (more := []) (by rw [hrs]; rfl) hg (d := r.m)
  obtain ⟨hF, hS, hap⟩ := fs_ok P
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨hF, hS, trivial⟩) ?_
  intro q q' b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hq : q < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hq' : q' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases q <;> interval_cases q' <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first | exact absurd rfl hne | exact hap | exact hap.symm

/-- **The entry's state matches an entry cut** (`E1`, `E2`). -/
theorem entry_match (P : r.Pre) {B : Cut2} (hB : B = E1 ∨ B = E2) :
    Match (B.envAt k r.gE r.m) B.S r.m := by
  have hg := gE_gh P
  have hfx := gE_fixed P
  have hrs : B.rs = rsFS ++ [] := by rcases hB with rfl | rfl <;> rfl
  have b0 := base0 (k := k) hrs hg (d := r.m)
  have b1 := base1 (k := k) hrs hg (d := r.m)
  have hregs : B.regs = (.rsp, .ptr 0 8) :: (.r10, .ptr 1 0) :: keepR := by
    rcases hB with rfl | rfl <;> rfl
  have hws : B.words = eW := by rcases hB with rfl | rfl <;> rfl
  have hal : B.aliases = [] := by rcases hB with rfl | rfl <;> rfl
  have hlb : B.labels = [] := by rcases hB with rfl | rfl <;> rfl
  have hvr : B.vregs = [] := by rcases hB with rfl | rfl <;> rfl
  have hbd : B.bounds = [] := by rcases hB with rfl | rfl <;> rfl
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by rw [hlb] at hp; cases hp)
    (fun p hp ↦ by rw [hal] at hp; cases hp) (fun p hp ↦ by rw [hvr] at hp; cases hp)
    (fun p hp ↦ by rw [hbd] at hp; cases hp)
  · rw [hregs] at hp
    simp only [keepR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf r.m = (B.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
      rw [b0, P.pre.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg r.m .r10 = (B.envAt k _ r.m).base 1 + BitVec.ofInt 64 0
      rw [b1, P.pre.r10]; exact (BitVec.add_zero _).symm
    · exact (hfx.regs .r12).symm
    · exact (hfx.regs .rbp).symm
  · rw [hws] at hw
    simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw
    change r.m.dmem.get? ((B.envAt k _ r.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (B.envAt k _ r.m)) i)
    rcases hw with rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
    · refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.pre.segW)) ?_ i hi
      show ((B.envAt k _ r.m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact known_of_wordAt (FrameAddress.frameW P.pre.aaW)
        (by show (r.gE 56).toNat = _; rw [hg.aa]
            exact toNat_ofNat_of_wordAt P.pre.aaW le_rfl) i hi
    · exact known_of_wordAt (FrameAddress.frameW P.pre.abW)
        (by show (r.gE 57).toNat = _; rw [hg.ab]
            exact toNat_ofNat_of_wordAt P.pre.abW le_rfl) i hi

/-- **The entry is at an entry cut** (`E1` at 6275, `E2` at 6287), the facts `Q` given. -/
theorem entry_at (P : r.Pre) {B : Cut2} (hB : B = E1 ∨ B = E2)
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hQ : Q r.gE r.m) :
    AtP k r B Q r.gE ⟨r.m, Host.addrOf (k + B.i)⟩ :=
  AtP.mk rfl (gE_fixed P) (entry_wf P (by rcases hB with rfl | rfl <;> rfl) (gE_gh P))
    (entry_match P hB) hQ

end PC

/-! ## The bounds panic -/

/-- **A leaf's RSP**, the frame's `8`: `R`. -/
theorem leaf_rsp {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more) (hg : r.Gh g)
    (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8)) :
    rspOf st'.data = r.c.R := by
  show st'.data.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = r.c.R
  rw [PC.base0 hrs hg]
  exact BitVec.sub_add_cancel _ _

/-- **The bounds panic** (`.LBB520_898`) from a leaf at RSP `R`, the frame mapped at the cut: a
stop entry. -/
theorem panic_leaf (hp : Placed ProverX64V3Clmul.Execute.SegmentsSegment.code k)
    (hA : AtP k r A Q g st) {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more) (hg : r.Gh g)
    (hmap : Mapped st.data.dmem (r.c.R - 8#64) 2808) (hnw : NoWrap (r.c.R - 8#64) 2808)
    (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hpc : st'.pc = Host.addrOf (k + panicAt)) :
    Eventually (step1 Host.exe) AtStop st' := by
  have hr := leaf_rsp hrs hg hm hrsp
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  obtain ⟨d, pc⟩ := st'
  dsimp only at hpc hr hk ⊢
  subst hpc
  have e : rspOf d - 8#64 = r.c.R - 8#64 := by rw [hr]
  exact stop898 hp (by rw [e]; exact fun i hi ↦ hk _ (hmap i (by omega)))
    (by rw [e]; unfold NoWrap at hnw ⊢; omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
