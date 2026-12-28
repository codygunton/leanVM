module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Leaf
import Mathlib.Tactic.IntervalCases

/-!
# An opcode handler's row piece (x86-64): a call on the segment

The piece's calls on the segment's machine (`Segment::over`, `grow_one` of the pending counts and
of the fixups) return with the callee's `SegCallPost`. `callSeg` turns one into `At2.callS`'s
obligations: what the callee changed is the segment (in the call's ranges `clim`), the callees'
outer memory or what was unmapped at the piece's entry (`Rc`); the machine on its segment after
it (`Seg`), the callee's own result.

- `Seg.own_out`, `Seg.blocks_out`, `Seg.table_out`, `Seg.cells_out`: what the runtime, the
  tables' blocks, `TABLE` and the own cells hold at a cut is the callees' outer memory or unmapped
  at the entry;
- `post_chgW`, `post_chg`: a byte a callee on the segment changed;
- `Rc`: the callees' outer memory and unmapped bytes, off a cut's regions;
- `callSegW`, `callSeg`: with or without the callee's own writes in the frame (a result).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **What a callee may write off a cut's regions**: the callees' outer memory or what was not
data memory at the piece's entry, in none of the environment's regions. -/
def Rc [Kraken.Labels] (r : RC) (E : Env) (a : BitVec 64) : Prop :=
  (r.O a ∨ Unm r.m a) ∧ ∀ (j : Nat) (b : BitVec 64) (n : Nat), E.regions[j]? = some (b, n) →
    ∀ i < n, b + BitVec.ofNat 64 i ≠ a

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

variable {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr} {d : MachineData}

/-- The runtime's bytes at a cut: the entry's, unmapped or the entry's tables' blocks. -/
theorem Seg.own_out (hS : r.Seg σc hc sc tbc d) {p : BitVec 64} (hp : σc.own p) :
    r.O p ∨ Unm r.m p := by
  rcases hS.step.own hp with h | h | h
  · exact .inl (.inl (.inl h))
  · exact .inr h
  · exact .inl (.inl (.inr (.inr (.inl h))))

/-- The tables' blocks at a cut. -/
theorem Seg.blocks_out (hS : r.Seg σc hc sc tbc d) {p : BitVec 64} (hp : InRegions hc.blocks p) :
    r.O p ∨ Unm r.m p := by
  rcases hS.step.src hp with h | h | h
  · exact .inl (.inl (.inl h))
  · exact .inr h
  · exact .inl (.inl (.inr (.inr (.inl h))))

/-- `TABLE`'s bytes at a cut. -/
theorem Seg.table_out (hS : r.Seg σc hc sc tbc d) {p : BitVec 64} (hp : TableMem tbc p) :
    r.O p ∨ Unm r.m p := by
  rcases hp with h | ⟨x, hx, hin⟩
  · exact .inl (.inl (.inr (.inr (.inr (.inr (.inl h))))))
  · cases ht : r.tb with
    | some y =>
      have e : tbc = r.tb := hS.step.table (by rw [ht]; rfl)
      exact .inl (.inl (.inr (.inr (.inr (.inr (.inr ⟨x, e.symm.trans hx, hin⟩))))))
    | none =>
      obtain ⟨b, hb, hpb⟩ := hin
      have hbn : b ∈ tableNew r.tb tbc := by rw [ht, hx]; exact hb
      rcases (handed_byte (hS.step.tableHanded b hbn) hpb).1 with h | h | h
      · exact .inl (.inl (.inl h))
      · exact .inr h
      · exact .inl (.inl (.inr (.inr (.inl h))))

/-- The own cells at a cut. -/
theorem Seg.cells_out (hS : r.Seg σc hc sc tbc d) {p : BitVec 64}
    (hp : OwnCells sc.seg r.c.pg r.c.n p) : r.O p := by
  obtain ⟨c, hc', ho, hin⟩ := hp
  refine .inl (.inr (.inr (.inr (.inl ⟨c, hc', ?_, hin⟩))))
  show segOwn r.s.seg c = true
  unfold segOwn at ho ⊢
  rw [← hS.own]
  exact ho

/-- **A byte a callee on the segment changed**, called at `d1` from a cut's machine on its
segment (RSP `R - 8`): the segment's, the callees' outer memory or unmapped at the entry. -/
theorem post_chgW (hS : r.Seg σc hc sc tbc d) {d1 d2 : MachineData}
    (hk1 : Kept d.dmem d1.dmem) (hr1 : rspOf d1 = r.c.R - 8#64) {sc' : SegMem GPow}
    {W' : BitVec 64 → Prop} {ret : SegHdrs → MachineData → Prop}
    (hp : SegCallPost r.c.rt r.c.S σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc sc'
      W' ret d1 d2) {a : BitVec 64} (hne : d2.dmem.get? a ≠ d1.dmem.get? a) :
    W' a ∨ InRange r.c.sa 272 a ∨ r.O a ∨ Unm r.m a := by
  obtain ⟨-, -, σ', h', tb', hrt, -, -, -, hts, -, -, hth, -, -⟩ := hp
  have hunm : (d1.dmem.get? a).isNone → Unm r.m a := fun h ↦
    isNone_of_kept hS.kept (isNone_of_kept hk1 h)
  have hc : σc.own a ∨ scratch d1 r.c.S a ∨
      (SegW r.c.sa hc sc.seg r.c.pg r.c.n a ∨ W' a ∨ TableMem tb' a) ∨
      (d1.dmem.get? a).isNone := by
    by_contra hn
    exact hne (hrt.2.2.2.1 a hn)
  rcases hc with h | h | ((h | h | h) | h | h) | h
  · exact .inr (.inr (hS.own_out h))
  · refine .inr (.inr (.inl (.inl (.inr (.inl ?_)))))
    unfold scratch at h
    rw [hr1] at h
    exact h
  · exact .inr (.inl h)
  · exact .inr (.inr (hS.blocks_out h))
  · exact .inr (.inr (.inl (hS.cells_out h)))
  · exact .inl h
  · rcases h with h | ⟨x, hx, b, hb, hin⟩
    · exact .inr (.inr (.inl (.inl (.inr (.inr (.inr (.inr (.inl h))))))))
    · cases htb : tbc with
      | some y =>
        have e : tb' = tbc := hts (by rw [htb]; rfl)
        exact .inr (.inr (hS.table_out (.inr ⟨x, by rw [← e]; exact hx, b, hb, hin⟩)))
      | none =>
        have hbn : b ∈ tableNew tbc tb' := by rw [htb, hx]; exact hb
        rcases (handed_byte (hth b hbn) hin).1 with h | h | h
        · exact .inr (.inr (hS.own_out h))
        · exact .inr (.inr (.inr (hunm h)))
        · exact .inr (.inr (hS.blocks_out h))
  · exact .inr (.inr (.inr (hunm h)))

/-- **A byte a callee on the segment changed**, the callee writing nothing of its own. -/
theorem post_chg (hS : r.Seg σc hc sc tbc d) {d1 d2 : MachineData}
    (hk1 : Kept d.dmem d1.dmem) (hr1 : rspOf d1 = r.c.R - 8#64) {sc' : SegMem GPow}
    {ret : SegHdrs → MachineData → Prop}
    (hp : SegCallPost r.c.rt r.c.S σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc sc'
      (fun _ ↦ False) ret d1 d2) {a : BitVec 64} (hne : d2.dmem.get? a ≠ d1.dmem.get? a) :
    InRange r.c.sa 272 a ∨ r.O a ∨ Unm r.m a :=
  (post_chgW hS hk1 hr1 hp hne).resolve_left id

/-- The bytes of a cut's regions below `3` (the frame, the segment, `malloc`'s GOT slot) are data
memory at the entry and not the callees' outer memory. -/
theorem low_regions (P : r.Loc) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} {j : Nat} (hj : j < 3) {b : BitVec 64}
    {n : Nat} (hb : (A.envAt k g d).regions[j]? = some (b, n)) :
    ∀ i < n, ¬ r.O (b + BitVec.ofNat 64 i) ∧ ¬ Unm r.m (b + BitVec.ofNat 64 i) := by
  have hreg := regions_gh (k := k) hrs hg (d := d)
  rw [hreg] at hb
  intro i hi
  interval_cases j <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact ⟨out_frame P i hi, not_isNone_of_isSome (by
      have := P.fr.mapped i hi; rwa [show frameReg r.c.R = (r.c.R - 8#64, 2808) from rfl] at this)⟩
  · exact ⟨out_seg P i hi, not_isNone_of_isSome (P.on.held.mapped _ List.mem_cons_self i hi)⟩
  · exact ⟨(got_facts P).2.2.2.2 i hi, not_isNone_of_isSome ((got_facts P).1.1 i hi)⟩

/-- `gC` keeps the ghosts `σ` and the results do not name. -/
theorem gC_keep {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {env : Env} {d2 : MachineData}
    {j : Nat} (hσ : σ.lookup j = none) (hres : (res.map (·.2)).contains j = false) :
    gC σ res [] env d2 j = env.vars j := by
  have := gC_gok σ res [] env d2 j (by simpa [exOf] using hres)
  rw [this]
  simp [sv, hσ, Sym.eval]

/-- **The ghosts after a call** whose `σ` and results keep `Gh`'s. -/
theorem gh_gC {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none && !(res.map (·.2)).contains j) = true)
    {A : Cut2} {g : Nat → BitVec 64} {d d2 : MachineData} (hg : r.Gh g) :
    r.Gh (gC σ res [] (A.envAt k g d) d2) := by
  simp only [ghKeys, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true] at hσ
  obtain ⟨⟨h17, h17'⟩, ⟨h20, h20'⟩, ⟨h27, h27'⟩, ⟨h33, h33'⟩⟩ := hσ
  exact ⟨(gC_keep h17 h17').trans hg.base, (gC_keep h20 h20').trans hg.sa,
    (gC_keep h27 h27').trans hg.got, (gC_keep h33 h33').trans hg.pc⟩

/-- **A call on the segment's machine**, from a cut `A` whose machine is on its segment as `sc`:
the walk's writes before the call (`lim`: the return slot, the segment, the frame off the rows'
area, regions from `3` on that a call on the segment writes) leave it on its segment as `sc1`; the
callee's `SegCallPost` to `sc'`, its result `ret`; at `B` with the facts `Q'`, the new regions
`Fresh2` and `B`'s aliases from the callee's return, or a stop entry. -/
theorem callSegW {E : RunCfg} (hF : E.Full) (hI : HIn E r.ctx) (P : r.Loc) {A B : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st)
    (hS : r.Seg σc hc sc tbc st.data) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σ res [] A B p S lim clim [] = true)
    (hrsp1 : S.reg .rsp = some (.ptr 0 0)) (hl : limOk lim = true)
    (hhi : ∀ a, InLim (A.envAt k g st.data) (lim.filter (3 ≤ ·.1)) a →
      SegW r.c.sa hc sc.seg r.c.pg r.c.n a)
    {sc1 : SegMem GPow} (hown1 : sc1.seg.own = sc.seg.own) (hg1 : sc1.mem.g = sc.mem.g)
    {hc1 : SegHdrs}
    (hH1 : SegHeld σc st1.data.dmem r.c.sa hc1 sc1 r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc)
    (hb1 : hc1.blocks = hc.blocks) (he1 : ∀ c ∈ emptyCtrls hc1, c ∈ emptyCtrls hc)
    {Pc : MachineData → Prop} {sc' : SegMem GPow} {ret : MachineData → SegHdrs → MachineData → Prop}
    {W' : MachineData → BitVec 64 → Prop}
    (hspec : E.SpecStop (Kraken.label! l) Pc (fun m m' ↦ SegCallPost r.c.rt r.c.S σc r.c.sa hc1 sc1
      r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc sc' (W' m) (ret m) m m'))
    (hW' : ∀ p, W' st1.data p →
      InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p)
    (hWc : ∀ a, W' st1.data a → InLim (A.envAt k g st.data) clim a)
    (hPc : SegCallPre r.c.rt r.c.S σc r.c.sa hc1 sc1 r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc
      st1.data → rspOf st1.data = r.c.R - 8#64 → Pc st1.data)
    (hown' : sc'.seg.own = sc1.seg.own)
    (hseg : ∀ a, InRange r.c.sa 272 a → InLim (A.envAt k g st.data) clim a)
    (hhigh : ∀ j, 3 ≤ j → ∀ b n, (A.envAt k g st.data).regions[j]? = some (b, n) → ∀ i' < n,
      InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i'))
    (hcov : (low (A.dirty ++ lim ++ clim)).all (covered σ (exOf res []) A B) = true)
    (hborn : highBorn A (A.dirty ++ lim ++ clim) = true)
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none && !(res.map (·.2)).contains j) = true)
    (hbd : B.bounds = [])
    (hB : ∀ st2 : MachineState, ∀ σ' h' tb', r.Seg σ' h' sc' tb' st2.data →
      ret st1.data h' st2.data → st2.data.df = false →
      Fresh2 r.m st2.data r.O B (gC σ res [] (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      Q' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually E.tr (fun st2 ↦
      r.At k B Q' (gC σ res [] (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  set V := A.envAt k g st.data with hV
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have hwl : writesWithin S lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf hwl
  have hr1 : rspOf st1.data = r.c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp1]
    show V.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h0]
    exact BitVec.add_zero _
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  -- The walk's writes: a step to the machine at the call.
  have hS1 : r.Seg σc hc1 sc1 tbc st1.data := by
    refine Seg.write P hS (rsp_at hrs hrsp hA) hdf (X := fun a ↦ InRange r.c.sa 272 a ∨
      InLim V (lim.filter (3 ≤ ·.1)) a) hk1 (hso1.mono fun a ha ↦ ?_) hown1 hg1 ?_ hH1 hb1 he1
    · rcases inLim_cls P h0 h1 hl ha with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
    · rintro a (h | h)
      · exact .inl h
      · exact hhi a h
  refine Eventually.bindR (At2.callSR hA (Stp := E.Stp) (B := B) (σ := σ) (res := res) (resM := [])
    (p := p) (cp := []) (H' := r.OutU) (P' := r.PF Q') (Rc := Rc r V) hm hpc hspec
    (hPc (Seg.callPre P hS1 hr1 hdf1) hr1) hi hok ?_) fun st2 h ↦ .done _ h
  intro st2 hq
  have hkc : Kept st1.data.dmem st2.data.dmem := by
    obtain ⟨-, -, σ', h', tb', hrt, -⟩ := hq
    exact hF.kept (hI.rt ▸ hS1.step.frame.2.1) (hI.rt ▸ hrt.2.1) hrt.2.2.1 (G := InRegions hc1.blocks)
      (fun _ ⟨b, hb, hin⟩ ↦ ⟨b, (hS1.step.held.live b hb).1, hin⟩) hrt.1.2
  obtain ⟨σ', h', tb', hsv, hdf2, hS2, hret⟩ :=
    Seg.callW P hS1 hr1 hW' hown' hkc hq
  obtain ⟨hfr, hal, hQ⟩ := hB st2 σ' h' tb' hS2 hret hdf2
  have hv := gC_gok σ res [] V st2.data
  refine ⟨⟨fun a ha ↦ ?_, fun a h ↦ h.1, fun j b n hb i' hi' h ↦ h.2 j b n hb i' hi' rfl,
    hsv.2, hsv.1⟩, ?_, hfr, hal, ?_, fun a ha ↦ ?_, gh_gC hσ hg, hdf2, hQ⟩
  · -- what the callee changed
    by_contra hne
    rcases post_chgW hS1 (fun _ h ↦ h) hr1 hq hne with hw | hs | hO
    · exact ha (.inl (hWc a hw))
    · exact ha (.inl (hseg a hs))
    · by_cases hreg : ∃ (j : Nat) (b : BitVec 64) (n : Nat), V.regions[j]? = some (b, n) ∧
          ∃ i' < n, b + BitVec.ofNat 64 i' = a
      · obtain ⟨j, b, n, hb, i', hi', rfl⟩ := hreg
        rcases Nat.lt_or_ge j 3 with hj | hj
        · obtain ⟨n1, n2⟩ := low_regions P hrs hg hj hb i' hi'
          exact hO.elim n1 n2
        · exact ha (.inl (hhigh j hj b n hb i' hi'))
      · exact ha (.inr (.inl ⟨hO, fun j b n hb i' hi' he ↦ hreg ⟨j, b, n, hb, i', hi', he⟩⟩))
  · intro c hc; cases hc
  · intro q hq; rw [hbd] at hq; cases hq
  · -- the cut's ranges
    rcases ha with ha | ha
    · rcases born_out hA hborn ha with ⟨q, hq, hlt, hin⟩ | h
      · exact .inl (covered_all hv hcov (inLim_low hq hlt hin))
      · exact .inr (.inr h)
    · exact .inr (.inr ha)

/-- **A call on the segment's machine** writing nothing of its own (`callSegW`). -/
theorem callSeg {E : RunCfg} (hF : E.Full) (hI : HIn E r.ctx) (P : r.Loc) {A B : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st)
    (hS : r.Seg σc hc sc tbc st.data) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σ res [] A B p S lim clim [] = true)
    (hrsp1 : S.reg .rsp = some (.ptr 0 0)) (hl : limOk lim = true)
    (hhi : ∀ a, InLim (A.envAt k g st.data) (lim.filter (3 ≤ ·.1)) a →
      SegW r.c.sa hc sc.seg r.c.pg r.c.n a)
    {sc1 : SegMem GPow} (hown1 : sc1.seg.own = sc.seg.own) (hg1 : sc1.mem.g = sc.mem.g)
    {hc1 : SegHdrs}
    (hH1 : SegHeld σc st1.data.dmem r.c.sa hc1 sc1 r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc)
    (hb1 : hc1.blocks = hc.blocks) (he1 : ∀ c ∈ emptyCtrls hc1, c ∈ emptyCtrls hc)
    {Pc : MachineData → Prop} {sc' : SegMem GPow} {ret : MachineData → SegHdrs → MachineData → Prop}
    (hspec : E.SpecStop (Kraken.label! l) Pc (fun m m' ↦ SegCallPost r.c.rt r.c.S σc r.c.sa hc1 sc1
      r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc sc' (fun _ ↦ False) (ret m) m m'))
    (hPc : SegCallPre r.c.rt r.c.S σc r.c.sa hc1 sc1 r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc
      st1.data → rspOf st1.data = r.c.R - 8#64 → Pc st1.data)
    (hown' : sc'.seg.own = sc1.seg.own)
    (hseg : ∀ a, InRange r.c.sa 272 a → InLim (A.envAt k g st.data) clim a)
    (hhigh : ∀ j, 3 ≤ j → ∀ b n, (A.envAt k g st.data).regions[j]? = some (b, n) → ∀ i' < n,
      InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i'))
    (hcov : (low (A.dirty ++ lim ++ clim)).all (covered σ (exOf res []) A B) = true)
    (hborn : highBorn A (A.dirty ++ lim ++ clim) = true)
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none && !(res.map (·.2)).contains j) = true)
    (hbd : B.bounds = [])
    (hB : ∀ st2 : MachineState, ∀ σ' h' tb', r.Seg σ' h' sc' tb' st2.data →
      ret st1.data h' st2.data → st2.data.df = false →
      Fresh2 r.m st2.data r.O B (gC σ res [] (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      Q' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually E.tr (fun st2 ↦
      r.At k B Q' (gC σ res [] (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 :=
  callSegW (W' := fun _ _ ↦ False) hF hI P hrs hrsp hA hS hm hpc hi hok hrsp1 hl hhi hown1 hg1 hH1 hb1 he1
    hspec (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) hPc hown' hseg hhigh hcov hborn hσ hbd hB

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
