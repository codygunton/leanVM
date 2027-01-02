module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Since
public import ProverX64V3Clmul.Execute.SegRun.Top.WalkRet
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopAWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call

/-!
# `segments::run`'s serial part (x86-64): the frame of its steps

Between two calls of `walk::<Mem>` the code writes its stack and blocks that it takes, and frees them
again. `Px` names what stays (`X.Ok`), `X.In xb Q` is the predicate at every cut: the ghosts `fx` are
the start's (`GSame`), `Since` with the blocks `xb` taken, and the cut's own facts `Q` on ghosts and memory.

- `Px.next`: a leaf at a template with windows (`Win`), or with none;
- `Px.call`, `Px.free`: a call that hands out blocks or none, and a `free` of a block taken;
- `Since.win`: a window of a live block.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim leaf_rsp base_ro)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (regions_of baseG_of_low apart_base wrs_eq)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverAsm.Commit.X64 (not_inRange_of_apart')

@[expose] public section

/-! ## The predicate at a cut -/

/-- **Where the steps start**, no step changing the ghosts `fx`: the call, `IN_TASK`'s address, the ghosts, `TABLE`, the objects' and the function's
blocks, the runtime and memory. -/
structure Px [Host] (fx : Nat → Bool) where
  c : Ctx
  it : BitVec 64
  g0 : Nat → BitVec 64
  tb : Option GPowHdr
  bl : List Region
  own : List Region
  σ0 : RtState
  d0 : DataMem

/-- The ghosts that no step changes. -/
def GSame (fx : Nat → Bool) (g0 g : Nat → BitVec 64) : Prop := ∀ j, fx j = true → g j = g0 j

/-- A substitution or a list of results that leaves those ghosts alone. -/
def σFree (fx : Nat → Bool) (σ : List (Nat × Sym)) : Bool := σ.all fun q ↦ !fx q.1
def exFree (fx : Nat → Bool) (ex : List Nat) : Bool := ex.all fun j ↦ !fx j

/-- **What holds where the steps start.** -/
structure Px.Ok [Host] {fx : Nat → Bool} (X : Px fx) : Prop where
  low : ∀ j < 45, fx j = true
  placed : PlacedBut 2006 code X.c.k
  layout : Layout X.c
  table0 : DlogTableAt X.c.σ0 X.c.m0.dmem X.c.tb0
  g : BaseG X.c X.it X.g0
  sofar : Sofar X.c X.σ0 (X.bl ++ X.own) X.tb X.d0
  env : RunEnv X.c X.σ0 X.tb X.d0
  argsEnv : ArgsEnv X.c X.σ0 X.d0

/-- **The predicate at a cut**, with the blocks `xb` taken since the start and the cut's facts `Q`. -/
def Px.In [Host] {fx : Nat → Bool} (X : Px fx) (xb : List Region) (Q : (Nat → BitVec 64) → DataMem → Prop) :
    (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  GSame fx X.g0 g ∧ m.df = false ∧ (∃ σ, Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ m.dmem) ∧ Q g m.dmem

/-- **At a cut.** -/
abbrev Px.At [Host] {fx : Nat → Bool} (X : Px fx) (B : Cut2) (xb : List Region) (Q : (Nat → BitVec 64) → DataMem → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 X.c.k X.c.m0 frameSize (Out X.c) NoH B (X.In xb Q) g st X.c.rel

/-- **A window**: mapped, not wrapping, not empty, outer memory. -/
structure Win [Host] (c : Ctx) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop where
  map : Mapped d b n
  noWrap : NoWrap b n
  pos : 0 < n
  out : ∀ i < n, Out c (b + BitVec.ofNat 64 i)

/-- **The windows `ws` of a template** (from region 13, `ro` its read-only regions): one that may be written is
apart from the base regions and from the other windows. -/
structure Wins [Host] (c : Ctx) (d : DataMem) (ro : List Nat) (ws : List (BitVec 64 × Nat)) : Prop where
  win : ∀ w ∈ ws, Win c d w.1 w.2
  base : ∀ (i : Nat) (w : BitVec 64 × Nat), ws[i]? = some w → 13 + i ∉ ro → ∀ r ∈ Top.baseRegions c, Apart w.1 w.2 r.1 r.2
  apart : ∀ (i j : Nat) (w v : BitVec 64 × Nat), ws[i]? = some w → ws[j]? = some v → i ≠ j →
    (13 + i ∉ ro ∨ 13 + j ∉ ro) → Apart w.1 w.2 v.1 v.2

/-- A fact of a 16-byte alignment in the frame. -/
def FrAlign (q : Sym × Nat) : Prop := ∃ o : Nat, q = alignFactAt 0 o 16 ∧ o < 2 ^ 64 ∧ (o + 8) % 16 = 0

end

public section

variable [Host] {fx : Nat → Bool} {X : Px fx} {xb nb : List Region} {Q Q' : (Nat → BitVec 64) → DataMem → Prop} {g g' : Nat → BitVec 64}
  {st st' : MachineState} {A B : Cut2} {c : Ctx} {d : DataMem} {tb : Option GPowHdr} {lv : List Region}
  {σ0 σ : RtState} {d0 : DataMem}

theorem GSame.base (h : GSame fx X.g0 g) (hX : X.Ok) : BaseG X.c X.it g :=
  baseG_of_low hX.g fun j hj ↦ h j (hX.low j hj)

omit [Host] in
/-- The ghosts of an edge. -/
theorem gSame_gOf [Host] {g0 : Nat → BitVec 64} (h : GSame fx g0 g) {σs : List (Nat × Sym)} (hσ : σFree fx σs = true)
    {E : Env} (hE : ∀ j, E.vars j = g j) : GSame fx g0 (gOf σs E) := fun j hj ↦ by
  have hn : σs.lookup j = none := List.lookup_eq_none_iff.mpr fun q hq ↦ by
    have h' := List.all_eq_true.mp hσ q hq
    simp only [bne_iff_ne, ne_eq]
    intro e
    rw [← e, hj] at h'
    cases h'
  show (sv σs j).eval E = _
  unfold sv
  rw [hn]
  exact (hE j).trans (h j hj)

omit [Host] in
/-- The ghosts after a call. -/
theorem gSame_gC [Host] {g0 : Nat → BitVec 64} (h : GSame fx g0 g) {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} (hσ : σFree fx σs = true) (hex : exFree fx (exOf res resM) = true) {E : Env}
    (hE : ∀ j, E.vars j = g j) (m : MachineData) : GSame fx g0 (gC σs res resM E m) := fun j hj ↦ by
  rw [gC_gok σs res resM E m j (Bool.eq_false_iff.mpr fun hc ↦ by
    have h' := List.all_eq_true.mp hex j (by simpa using hc)
    rw [hj] at h'
    cases h')]
  exact gSame_gOf h hσ hE j hj

/-- Other facts at the same cut. -/
theorem Px.At.imp (h : X.At A xb Q g st) (hQ : (∃ σ, Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ st.data.dmem) →
    Q g st.data.dmem → Q' g st.data.dmem) : X.At A xb Q' g st :=
  { h with p := ⟨h.p.1, h.p.2.1, h.p.2.2.1, hQ h.p.2.2.1 h.p.2.2.2⟩ }

omit [Host] in
/-- **What a check of a leaf's writes says.** -/
theorem edgeOk2_writes {σs : List (Nat × Sym)} {p : Nat} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σs A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

omit [Host] in
/-- The same for a call's leaf. -/
theorem callOk2_writes {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM cp : List (Nat × Nat × Nat)} {p : Nat}
    {S : SState} {lim clim : List (Nat × Nat × Nat)} (h : callOk2 σs res resM A B p S lim clim cp = true) :
    writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

omit [Host] in
/-- A leaf that writes no range writes nothing. -/
theorem writes_nil {S : SState} (h : writesWithin S [] = true) : S.mem = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun w hw ↦ by simpa using List.all_eq_true.mp h w hw

/-! ## Windows -/

/-- The writable regions are apart from a live block. -/
theorem wrs_live (hL : Layout c) (h : Sofar c σ lv tb d) {b : Region} (hb : b ∈ σ.live) :
    ∀ w ∈ wrs c, Apart w.1 w.2 b.1 b.2 := fun w hw ↦ by
  have hw' := hw
  rw [wrs_eq] at hw'
  have hpos : 0 < w.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
  exact apart_of_inRange hpos (h.apart.2.2 b hb).2.2.2.2.1 fun q h1 h2 ↦ h.out_of_live hL hb h2 ⟨w, hw, h1⟩

/-- **A window of a block of the call.** -/
theorem live_win (hL : Layout c) (h : Sofar c σ lv tb d) {b : BitVec 64} {N : Nat} (hb : (b, N) ∈ lv) {x n : Nat}
    (hn : 0 < n) (hx : x + n ≤ N) : Win c d (b + BitVec.ofNat 64 x) n ∧
      ∀ r ∈ Top.baseRegions c, Apart (b + BitVec.ofNat 64 x) n r.1 r.2 := by
  have hl := h.live_of_lv hb
  have W := Merge.win_of_live hL h hb hl (wrs_live hL h hl) hn hx
  exact ⟨⟨W.1, W.2.1, hn, W.2.2.2⟩, W.2.2.1⟩

/-- Windows of two different blocks are apart. -/
theorem win_apart (h : Sofar c σ lv tb d) {b b' : BitVec 64} {N N' : Nat} (hb : (b, N) ∈ σ.live) (hb' : (b', N') ∈ σ.live)
    (hne : (b, N) ≠ (b', N')) {x n x' n' : Nat} (hn : 0 < n) (hn' : 0 < n') (hx : x + n ≤ N) (hx' : x' + n' ≤ N') :
    Apart (b + BitVec.ofNat 64 x) n (b' + BitVec.ofNat 64 x') n' := by
  have hap := ProverX64V3Clmul.KeccakGkr.apart_of_pairwise h.apart.2.1 hb hb' hne
  exact Merge.apart_win (h.apart.2.2 _ hb).2.1 hn hx (Merge.apart_swap
    (Merge.apart_win (h.apart.2.2 _ hb').2.1 hn' hx' (Merge.apart_swap hap)))

/-- No window. -/
theorem Wins.nil {ro : List Nat} : Wins c d ro [] :=
  ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ _ h ↦ by simp at h, fun _ _ _ _ h ↦ by simp at h⟩

/-- One window. -/
theorem Wins.one {ro : List Nat} {b : BitVec 64} {n : Nat} (h : Win c d b n)
    (hb : 13 ∉ ro → ∀ r ∈ Top.baseRegions c, Apart b n r.1 r.2) : Wins c d ro [(b, n)] := by
  refine ⟨fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact h, fun i w hi hr ↦ ?_, fun i j w v hi hj hne ↦ ?_⟩
  · have h0 : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
    obtain rfl : i = 0 := by omega
    obtain rfl := Option.some.inj hi
    exact hb hr
  · have h0 : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
    have h1 : j < 1 := (List.getElem?_eq_some_iff.mp hj).1
    omega

/-- Two windows. -/
theorem Wins.two {ro : List Nat} {b b' : BitVec 64} {n n' : Nat} (h : Win c d b n) (h' : Win c d b' n')
    (hb : 13 ∉ ro → ∀ r ∈ Top.baseRegions c, Apart b n r.1 r.2)
    (hb' : 14 ∉ ro → ∀ r ∈ Top.baseRegions c, Apart b' n' r.1 r.2) (hap : Apart b n b' n') :
    Wins c d ro [(b, n), (b', n')] := by
  refine ⟨fun w hw ↦ ?_, fun i w hi hr ↦ ?_, fun i j w v hi hj hne _ ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [h, h']
  · match i, hi with
    | 0, hi => obtain rfl := Option.some.inj hi; exact hb hr
    | 1, hi => obtain rfl := Option.some.inj hi; exact hb' hr
  · match i, j, hi, hj with
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 0, 1, hi, hj =>
      obtain rfl := Option.some.inj hi
      obtain rfl := Option.some.inj hj
      exact hap
    | 1, 0, hi, hj =>
      obtain rfl := Option.some.inj hi
      obtain rfl := Option.some.inj hj
      exact Merge.apart_swap hap

/-- Three windows, the first two read-only. -/
theorem Wins.three {ro : List Nat} {b b' b'' : BitVec 64} {n n' n'' : Nat} (h : Win c d b n) (h' : Win c d b' n')
    (h'' : Win c d b'' n'') (h13 : 13 ∈ ro) (h14 : 14 ∈ ro)
    (hb : ∀ r ∈ Top.baseRegions c, Apart b'' n'' r.1 r.2) (hap : Apart b n b'' n'') (hap' : Apart b' n' b'' n'') :
    Wins c d ro [(b, n), (b', n'), (b'', n'')] := by
  refine ⟨fun w hw ↦ ?_, fun i w hi hr ↦ ?_, fun i j w v hi hj hne hro ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [h, h', h'']
  · match i, hi with
    | 0, hi => exact absurd h13 hr
    | 1, hi => exact absurd h14 hr
    | 2, hi => obtain rfl := Option.some.inj hi; exact hb
  · match i, j, hi, hj with
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, 2, _, _ => exact absurd rfl hne
    | 0, 1, _, _ => exact hro.elim (absurd h13) (absurd h14)
    | 1, 0, _, _ => exact hro.elim (absurd h14) (absurd h13)
    | 0, 2, hi, hj =>
      obtain rfl := Option.some.inj hi
      obtain rfl := Option.some.inj hj
      exact hap
    | 2, 0, hi, hj =>
      obtain rfl := Option.some.inj hi
      obtain rfl := Option.some.inj hj
      exact Merge.apart_swap hap
    | 1, 2, hi, hj =>
      obtain rfl := Option.some.inj hi
      obtain rfl := Option.some.inj hj
      exact hap'
    | 2, 1, hi, hj =>
      obtain rfl := Option.some.inj hi
      obtain rfl := Option.some.inj hj
      exact Merge.apart_swap hap'

/-- **The windows are fresh at a template.** -/
theorem Wins.fresh (hg : BaseG c X.it g) {ws : List (Nat × Nat)} (hrs : B.rs = baseRs ++ ws) {ro : List Nat}
    (hro : B.ro = baseRo ++ ro) (hborn : ∀ i < ws.length, 13 + i ∈ B.born) {m : MachineData}
    (hW : Wins c m.dmem B.ro (ws.map fun q ↦ (g q.1, q.2))) : Fresh2 c.m0 m (Out c) B g 13 := by
  have hR := regions_of hg hrs
  have hget : ∀ r b k, 13 ≤ r → (B.regions g)[r]? = some (b, k) →
      (ws.map fun q ↦ (g q.1, q.2))[r - 13]? = some (b, k) := fun r b k hr hb ↦ by
    rwa [hR, List.getElem?_append_right (by rw [baseRegions_length]; omega), baseRegions_length] at hb
  intro r hr b k hb
  have hq := hget r b k hr hb
  have hk : r - 13 < ws.length := by simpa using (List.getElem?_eq_some_iff.mp hq).1
  have hre : 13 + (r - 13) = r := Nat.add_sub_cancel' hr
  have W := hW.win _ (List.mem_of_getElem? hq)
  refine ⟨W.map, W.noWrap, fun r2 b2 k2 hne h2 hor ↦ ?_, fun h ↦ absurd (hre ▸ hborn _ hk) h,
    fun _ i hi ↦ .inl (W.out i hi)⟩
  rcases Nat.lt_or_ge r2 13 with h13 | h13
  · rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact h13)] at h2
    by_cases hrr : r ∈ B.ro
    · have hr2 : r2 ∉ baseRo := fun h ↦ hor.elim (fun h' ↦ h' hrr) fun h' ↦ h' (hro ▸ List.mem_append_left _ h)
      have hw := wrs_of_wIdx (wIdx_of r2 h13 hr2) h2
      have hpos : 0 < k2 := by
        have hw' := hw
        rw [wrs_eq] at hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw'
        rcases hw' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
      refine apart_of_inRange W.pos hpos fun q h1 h3 ↦ ?_
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h1
      exact W.out i hi ⟨_, hw, h3⟩
    · exact hW.base (r - 13) _ hq (by rwa [hre]) _ (List.mem_of_getElem? h2)
  · exact hW.apart (r - 13) (r2 - 13) _ _ hq (hget r2 b2 k2 h13 h2) (by omega)
      (by rwa [hre, Nat.add_sub_cancel' h13])

/-- The frame's alignments hold. -/
theorem frAlign_ok (hL : Layout c) (hg : BaseG c X.it g) {E : Env} (h0 : E.regions[0]? = some (c.R - 8#64, 2456))
    {q : Sym × Nat} (hq : FrAlign q) : (q.1.eval E).toNat < q.2 := by
  obtain ⟨o, rfl, ho, h16⟩ := hq
  have hb : (c.R - 8#64).toNat % 16 = 8 := by
    rw [← hg.g17, hg.fixed.base_eq]
    exact toNat_sub2448_mod16 hL.align
  show (BinOp.apply .and .W64 ((Sym.ptr 0 (o : Int)).eval E) (BitVec.ofNat 64 15)).toNat < 1
  rw [eval_ptr h0 o]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, toNat_add_mod16 hb ho,
    Nat.add_comm, h16]
  decide

/-! ## A leaf at the next template -/

/-- The base regions of a template. -/
theorem base_get (hg : BaseG c X.it g) {ws : List (Nat × Nat)} (hrs : B.rs = baseRs ++ ws) {r : Nat} (hr : r < 13) :
    (B.regions g)[r]? = (Top.baseRegions c)[r]? := by
  rw [regions_of hg hrs, List.getElem?_append_left (by rw [baseRegions_length]; exact hr)]

/-- **A leaf at a template with the windows `ws`**: it writes the stack (`limF`) and blocks taken since (`limX`). -/
theorem Px.next (hX : X.Ok) (hA : X.At A xb Q g st) {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    {ws : List (Nat × Nat)} (hrs : B.rs = baseRs ++ ws) {ro : List Nat} (hro : B.ro = baseRo ++ ro)
    (hborn : ∀ i < ws.length, 13 + i ∈ B.born) {bd : List (Sym × Nat)} (hbd : B.bounds = spillAligned ++ bd)
    {S : SState} (hm : Match (A.envAt X.c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (X.c.k + B.i))
    {σs : List (Nat × Sym)} (hσ : σFree fx σs = true) {lim limF : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B 13 S lim = true) (hcv : (A.dirty ++ limF).all (covered σs [] A B) = true)
    (hF : FrLim limF) (hlim : ∀ q ∈ lim, q ∈ limF ∨ ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → InRegions xb p)
    (hW : ∀ σ, Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ st'.data.dmem → Q' (gOf σs (A.envAt X.c.k g st.data)) st'.data.dmem →
      Wins X.c st'.data.dmem B.ro (ws.map fun q ↦ (gOf σs (A.envAt X.c.k g st.data) q.1, q.2)) ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data) =
        (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      ∀ q ∈ bd, FrAlign q ∨ (q.1.eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data)).toNat < q.2)
    (hQ : ∀ σ, Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ st'.data.dmem → Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt X.c.k g st.data) lim) →
      Q' (gOf σs (A.envAt X.c.k g st.data)) st'.data.dmem) :
    X.At B xb Q' (gOf σs (A.envAt X.c.k g st.data)) st' := by
  obtain ⟨hgs, hdf, ⟨σ, hS⟩, -⟩ := hA.p
  have hL := hX.layout
  have hg := hgs.base hX
  have h0 : (A.envAt X.c.k g st.data).regions[0]? = some (X.c.R - 8#64, 2456) := (base_get hg hA0 (by decide)).trans rfl
  have hw := edgeOk2_writes hok
  have hso := hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hfr : ∀ p, InLim (A.envAt X.c.k g st.data) limF p → scratch X.c.m0 (X.c.S + segRunFrame) p := fun p hp ↦
    Merge.frameLim_scratch hS.sofar h0 (fun q hq ↦ ⟨(hF q hq).1, by have := (hF q hq).2; omega⟩) hp
  have hwr : ∀ p, InLim (A.envAt X.c.k g st.data) lim p →
      scratch X.c.m0 (X.c.S + segRunFrame) p ∨ InRegions xb p := fun p ⟨q, hq, h⟩ ↦
    (hlim q hq).elim (fun hq' ↦ .inl (hfr p ⟨q, hq', h⟩)) fun hq' ↦ .inr (hq' p ⟨q, List.mem_singleton_self _, h⟩)
  have hS' := hS.write hk hso hwr
  have hgs' := gSame_gOf (E := A.envAt X.c.k g st.data) hgs hσ fun _ ↦ rfl
  have hg' := hgs'.base hX
  have hq' := hQ σ hS' hk hso
  obtain ⟨w1, w2, w3⟩ := hW σ hS' hq'
  have hB : ∀ r < 13, (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data).regions[r]? =
      (Top.baseRegions X.c)[r]? := fun r hr ↦ base_get hg' hrs hr
  refine hA.next_out hm hpc hok (w1.fresh hg' hrs hro hborn) w2 (fun q hq ↦ ?_) (fun a h ↦ ?_)
    ⟨hgs', hm.df.trans hdf, ⟨σ, hS'⟩, hq'⟩
  · rw [hbd] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact spill_ok hg' hL ((hB 0 (by decide)).trans rfl) ((hB 10 (by decide)).trans rfl)
        ((hB 11 (by decide)).trans rfl) q hq
    · exact (w3 q hq).elim (frAlign_ok hL hg' ((hB 0 (by decide)).trans rfl)) id
  · have hc : InLim (A.envAt X.c.k g st.data) (A.dirty ++ limF) a →
        InLim (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data) B.dirty a := fun h ↦
      (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcv (fun _ h ↦ h) a (.inl h)).elim id
        False.elim
    rcases h with h | h
    · rcases inLim_append.mp h with h | ⟨q, hq, h⟩
      · exact .inl (hc (inLim_append.mpr (.inl h)))
      · rcases hlim q hq with hq' | hq'
        · exact .inl (hc (inLim_append.mpr (.inr ⟨q, hq', h⟩)))
        · obtain ⟨b, hb, hin⟩ := hq' a ⟨q, List.mem_singleton_self _, h⟩
          exact .inr (.inr (hS.sofar.out_of_live hL (hS.live hb) hin))
    · exact False.elim h

/-- **A leaf at a template without windows.** -/
theorem Px.next0 (hX : X.Ok) (hA : X.At A xb Q g st) {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    (hrs : B.rs = baseRs) (hro : B.ro = baseRo) (hal : B.aliases = []) {bd : List (Sym × Nat)}
    (hbd : B.bounds = spillAligned ++ bd) (hfa : ∀ q ∈ bd, FrAlign q)
    {S : SState} (hm : Match (A.envAt X.c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (X.c.k + B.i))
    {σs : List (Nat × Sym)} (hσ : σFree fx σs = true) {lim limF : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B 13 S lim = true) (hcv : (A.dirty ++ limF).all (covered σs [] A B) = true)
    (hF : FrLim limF) (hlim : ∀ q ∈ lim, q ∈ limF ∨ ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → InRegions xb p)
    (hQ : ∀ σ, Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ st'.data.dmem → Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt X.c.k g st.data) lim) →
      Q' (gOf σs (A.envAt X.c.k g st.data)) st'.data.dmem) :
    X.At B xb Q' (gOf σs (A.envAt X.c.k g st.data)) st' :=
  Px.next hX hA hA0 (ws := []) (ro := []) (by rw [hrs, List.append_nil]) (by rw [hro, List.append_nil])
    (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hbd hm hpc hσ hok hcv hF hlim
    (fun _ _ _ ↦ ⟨Wins.nil, fun q hq ↦ absurd (hal ▸ hq) List.not_mem_nil, fun q hq ↦ .inl (hfa q hq)⟩) hQ

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
