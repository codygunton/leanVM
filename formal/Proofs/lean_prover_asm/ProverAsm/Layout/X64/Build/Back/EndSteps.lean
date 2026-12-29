module

public import ProverAsm.Layout.X64.Build.Back.EndFree
public import ProverAsm.Layout.X64.Build.Disp.Taken

/-!
# The build's end (S6) (x86-64): the start's blocks given back, the execution moved

- `EndM rem`: the facts after the execution's move: the blocks `rem` of `a.taken` are still to give back, the others are
back; the moved execution's words.
- `rem_free`: `free` of the next of them. `end_edge`: an edge between two of these cuts.
- `move_call`: the `memcpy` of the execution.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

@[expose] public section

/-- The pages' blocks, their `Vec`'s, the unconstrained reads'. -/
def pagesL (a : BuildArgs) : List (BitVec 64 × Nat) := (List.range a.mem.pages.size).map fun p ↦
    (a.pages p, 32 * 2 ^ 16)
def vecL (a : BuildArgs) : List (BitVec 64 × Nat) := if a.pagesCap = 0 then [] else [(a.pagesBuf, 8 * a.pagesCap)]
def urL (a : BuildArgs) : List (BitVec 64 × Nat) := if a.urCap = 0 then [] else [(a.urBuf, 4 * a.urCap)]

/-- The moved execution's words that the end reads, as ghosts. -/
structure ExW (a : BuildArgs) (g : Nat → BitVec 64) : Prop where
  cap : g 264 = BitVec.ofNat 64 a.pagesCap
  buf : g 265 = a.pagesBuf
  len : g 266 = BitVec.ofNat 64 a.mem.pages.size
  urCap : g 267 = BitVec.ofNat 64 a.urCap
  urBuf : g 268 = a.urBuf
  used : g 271 = BitVec.ofNat 64 a.memUsed

/-- **The facts after the execution's move**, the blocks `rem` still to give back. -/
def EndM [Host] (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64)
    (m0 : MachineData) (rem : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ fr l σ, (fr ++ rem).Perm a.taken ∧ EndF Q rt S σ0 T pool wp cell sc a cd tb m0 [] fr l σ g d ∧ ExW a g ∧
    ∀ i < 296, d.dmem.get? (rspOf m0 + BitVec.ofNat 64 (480 + i)) = m0.dmem.get? (proveBuildLoc.exec m0 +
        BitVec.ofNat 64 i)

end

public section

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr rem : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {st st1 : MachineState} {q : BitVec 64}

/-- The blocks of `a.taken` are pairwise apart. -/
theorem taken_pw (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) : a.taken.Pairwise fun r r' ↦
    Apart r.1 r.2 r'.1 r'.2 :=
  (List.pairwise_append.1 (List.pairwise_append.1 h.front_pw).1).2.1

/-- What is still to give back: of `a.taken`, no byte of the blocks given back. -/
theorem rem_facts (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hp : (fr ++ rem).Perm a.taken)
    :
    (∀ b ∈ fr, b ∈ a.taken) ∧ (∀ x ∈ rem, x ∈ a.taken ∧ ∀ q, InRange x.1 x.2 q → ¬ InRegions fr q) ∧
      rem.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have hpw : (fr ++ rem).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
    (hp.pairwise_iff fun h ↦ by unfold Apart at *; omega).2 (taken_pw h)
  obtain ⟨-, h2, h3⟩ := List.pairwise_append.1 hpw
  have h1 : ∀ b ∈ fr, b ∈ a.taken := fun b hb ↦ hp.mem_iff.1 (List.mem_append_left _ hb)
  have nw : ∀ {x}, x ∈ a.taken → NoWrap x.1 x.2 := fun hx ↦ (h.rtPre.2.2.1.2.2 _ (taken_live h hx)).2.1
  refine ⟨h1, fun x hx ↦ ⟨hp.mem_iff.1 (List.mem_append_right _ hx), fun q hq ⟨b, hb, hin⟩ ↦ ?_⟩, h2⟩
  exact Fragment.not_apart (nw (h1 b hb)) (nw (hp.mem_iff.1 (List.mem_append_right _ hx))) hin hq (h3 b hb x hx)

/-- A byte of a block of `a.taken` that is not given back is not loose. -/
theorem taken_firm (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {x : BitVec 64 × Nat}
    (hx : x ∈ a.taken) (hq : InRange x.1 x.2 q)
    (hfr : ¬ InRegions fr q) : ¬ LooseF σ0 T sc fr m0 q := by
  have hr : x ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ traceBlocks m0.dmem
    (off (proveBuildLoc.exec m0) 56) :=
    List.mem_append_left _ (List.mem_append_right _ hx)
  rintro ((h1 | h1 | ⟨i, hi, h1⟩) | h1)
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact h.rtPre.2.2.1.1 x (taken_live h hx) j hj h1
  · exact unm_none h1 (BarFix.mapped (h.rtPre.2.2.1.2.2 x (taken_live h hx)).1 hq)
  · exact h.scratchPre q ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
      ⟨x, List.mem_append_left _ hr, hq⟩
  · exact hfr h1

theorem taken_pos (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {x : BitVec 64 × Nat}
    (hx : x ∈ a.taken) : InRange x.1 x.2 x.1 := by
  have := (h.rtPre.2.2.1.2.2 x (taken_live h hx)).2.2.2.2.1
  simp [InRange, this]

/-- A block still to give back is live, and no worker's line. -/
theorem rem_live (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {d : MachineData}
    (hp : (fr ++ rem).Perm
    a.taken)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
    {x : BitVec 64 × Nat} (hx : x ∈ rem) :
    x ∈ σ.live ∧ ∀ i < T, x ≠ lineBlock (l i) := by
  obtain ⟨-, f2, -⟩ := rem_facts h hp
  obtain ⟨ht, hn⟩ := f2 x hx
  have h0 := taken_pos h ht
  refine ⟨?_, fun i hi he ↦ taken_firm h ht h0 (hn _ h0) (P.lines i hi _ (he ▸ h0))⟩
  rcases P.live_or (taken_live h ht) with hy | hy | hy
  · obtain ⟨i, hi, he⟩ := List.mem_map.1 hy
    exact absurd he.symm (S3.taken_line h ht (List.mem_range.1 hi))
  · exact absurd ⟨x, hy, h0⟩ (hn _ h0)
  · exact hy

/-- The callees' return slot is below the frame. -/
theorem limZ_below (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hA : AtT cd m0 A P g st)
    (h0 : A.rs[0]? = some (17, 2888 + 8))
    (hq : InLim (A.envAt cd g st.data) limZ q) : Fragment.InFrag m0 2888 q ∧ q.toNat < (rspOf m0).toNat := by
  have hr := Fragment.region0 hA h0 st.data
  refine ⟨Fragment.inFrag_of_inLim hr h.frame.noWrap (lim := limZ) (by decide) hq, ?_⟩
  obtain ⟨x, hx, b, n, hb, h1, h2⟩ := hq
  obtain rfl := List.mem_singleton.1 hx
  rw [show (A.envAt cd g st.data).regions[0]? = _ from hr] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have h8 := h.frame.1
  rw [Fragment.fragBase_toNat h8] at h2
  simp only at h2
  omega

/-- A byte of the frame from RSP on is not on the callees' stack. -/
theorem frame_up (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {i : Nat} (hi : i < 2888) :
    ¬ scratch m0 S (rspOf m0 + BitVec.ofNat 64 i) ∧ (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := by
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e := toNat_add_ofNat (rspOf m0) i (by omega)
  refine ⟨fun hs ↦ ?_, e⟩
  unfold scratch at hs
  rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1, e] at hs
  omega

omit [Host] in
/-- The ghosts of an edge of the end: those below `272` stay. -/
theorem ExW.congr {g' : Nat → BitVec 64} (hw : ExW a g) (he : ∀ j < 272, g' j = g j) : ExW a g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
  exact ⟨by rw [he _ (by decide)]; exact h1, by rw [he _ (by decide)]; exact h2, by rw [he _ (by decide)]; exact h3,
    by rw [he _ (by decide)]; exact h4,
    by rw [he _ (by decide)]; exact h5, by rw [he _ (by decide)]; exact h6⟩

/-- **`free` of the next of the start's blocks**, from a leaf of a walk from `A` that writes the return slot, to the cut
`B`. The regions past `rsF` lie in blocks still to give back. -/
theorem rem_free (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr) {y : BitVec 64 × Nat}
    (hA : AtT cd m0 A P g st) {rest : List (Nat × Nat)} (hAr : A.rs = rsF ++ rest) (hAl : A.labels = labs1)
    (H : EndM Q rt S σ0 T pool wp cell sc a cd tb m0 (y :: rem) g st.data) {lf : Leaf} (hstop : lf.stop = .call "free"
    B.i
    ∨ lf.stop = .callAt
      (.label "free") B.i)
    (hok : callT A limZ { e := { B := B, call := some "free" } } lf.S = true) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hrs : B.rs.length ≤ pB (σB { B := B, call := some "free" } lf.S) [] A B)
    (ho : ∀ p ∈ σB { B := B, call := some "free" } lf.S, 272 ≤ p.1)
    (hl : lf.Holds (A.envAt cd g st.data) cd st1) (hrdi : reg st1.data .rdi = y.1)
    (hrest : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt cd g st.data).regions[r]? = some (b, n) → 23 ≤ r → ∀ i < n,
      ∃ x ∈ rem, InRange x.1 x.2 (b + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtT cd m0 B (fun g' d ↦ EndM Q rt S σ0 T pool wp cell sc a cd tb m0 rem
        g' d ∧
      g' = gOf (σB { B := B, call := some "free" } lf.S) (A.envAt cd g st.data)) g' st2) st1 := by
  have hS8 : 8 ≤ S := by omega
  have h0 : A.rs[0]? = some (17, 2888 + 8) := by rw [hAr]; rfl
  obtain ⟨fr, l, σ, hp, HE, hw, hmv⟩ := H
  obtain ⟨f1, f2, f3⟩ := rem_facts h hp
  obtain ⟨hyt, hyn⟩ := f2 y List.mem_cons_self
  obtain ⟨hyl, hyline⟩ := rem_live h hp HE.past List.mem_cons_self
  have hla := HE.past.rt.1.2.1
  have he : ∀ j < 272, gOf (σB { B := B, call := some "free" } lf.S) (A.envAt cd g st.data) j = g j := fun j hj ↦
      gOf_low ho _ hj
  have frl : ∀ {x : BitVec 64 × Nat} {q}, 0 < x.2 → FreshK σ0 σ m0 x st.data → InRange x.1 x.2 q → LooseF σ0 T sc [] m0
      q ∧ x ≠ y ∧
      ¬ InRange y.1 y.2 q ∧ ¬ σ.own q ∧ (st.data.dmem.get? q).isSome ∧ ¬ scratch m0 S q := fun {x q} hx0 hf hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    have hlo : LooseF σ0 T sc [] m0 (x.1 + BitVec.ofNat 64 i) := looseF_own (hf.2.2.2.2 i hi)
    have hne : x ≠ y := fun e ↦ hf.2.1 (by rw [e]; exact taken_live h hyt)
    refine ⟨hlo, hne, fun hy ↦ live_not_both hla hf.1 hyl hne hq hy, hla.1 _ hf.1 i hi, hf.2.2.1 i hi, fun hs ↦ ?_⟩
    refine (loose_off h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) hlo).2.2 ?_
    unfold scratch at hs
    unfold scratchRet
    exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
  refine (free_call (fr2 := fr ++ [y]) h hSr hfree hA h0 HE.base.1 (lim := limZ) (fun q hq ↦
      .inl (limZ_below h hA h0 hq).1) hstop hok hrsp hrs hl
    HE.past
    hrdi hyl (fun q hq ↦ .inr ⟨y, List.mem_append_right _ (List.mem_singleton_self _), hq⟩)
    (fun b hb ↦ (List.mem_append.1 hb).elim (f1 b) fun hb ↦ List.mem_singleton.1 hb ▸ hyt) (fun b hb ↦
    List.mem_append_left _ hb)
    (fun _ _ ↦ List.mem_append_right _ (List.mem_singleton_self _)) hyline (fun r b n hr i hi ↦ ?_) fun σ2 st2 P2 hlive
    hdf same ↦ ?_)
  · by_cases hlt : r < 23
    · rcases regF_cls hA hAr hAl HE.base HE.con0 HE.con1 hr hlt hi with hx | ⟨x, hx, hin⟩
      · exact .inl hx
      · obtain ⟨wins, b', ba, -, -, e3⟩ := HE.ex
        have hx' : x ∈ [] ++ blocksW g ba (bcF a (winsB a wins) b') := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp [blocksW]
        have hx0 : 0 < x.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact Nat.succ_pos _
        have hf := e3.fresh x hx' hx0
        obtain ⟨-, t2, -, -, -, t6⟩ := frl hx0 hf hin
        exact .inr ⟨t6, x, hf.1, hin, t2⟩
    · obtain ⟨x, hx, hin⟩ := hrest r b n hr (by omega) i hi
      have hxt := (f2 x (List.mem_cons_of_mem _ hx)).1
      refine .inr ⟨fun hs ↦ (S3.taken_byte h hS8 ⟨x, hxt, hin⟩).2.1 ?_, x,
          (rem_live h hp HE.past (List.mem_cons_of_mem _ hx)).1, hin, fun e ↦ ?_⟩
      · unfold scratch at hs
        unfold scratchRet
        exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
      · have := (List.pairwise_cons.1 f3).1 x hx
        rw [e] at this
        have nw := (h.rtPre.2.2.1.2.2 y (taken_live h hyt)).2.1
        exact Fragment.not_apart nw nw (taken_pos h hyt) (taken_pos h hyt) this
  · refine ⟨⟨fr ++ [y], l, σ2, by rw [List.append_assoc]; exact hp,
      HE.next (xs := []) (ys := []) (fun j hj ↦ he j (by omega)) (he 214 (by decide)) hdf P2
      fun x hx0 hf hxl _ ↦ ⟨?_, fun q hq ↦ ?_⟩, hw.congr he, fun i hi ↦ ?_⟩, rfl⟩
    · rw [hlive]
      exact (List.mem_erase_of_ne fun e ↦ hf.2.1 (by rw [e]; exact taken_live h hyt)).2 hf.1
    · obtain ⟨t1, -, t3, t4, t5, t6⟩ := frl hx0 hf hq
      exact same q t5 t4 t6 (fun hi ↦ (loose_off h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) t1).1
          (limZ_below h hA h0 hi).1) t3
    · obtain ⟨u1, u2⟩ := frame_up h (i := 480 + i) (by omega)
      have hin : Fragment.InFrag m0 2888 (rspOf m0 + BitVec.ofNat 64 (480 + i)) :=
          h.frame.inFrag_iff.2 (by rw [u2]; omega)
      obtain ⟨v1, -, v3⟩ := HE.past.inFrag h hS8 hin
      refine (same _ v3 v1 u1 (fun hx ↦ ?_) fun hx ↦ (S3.taken_byte h hS8 ⟨y, hyt, hx⟩).2.2.1 hin).trans (hmv i hi)
      have := (limZ_below h hA h0 hx).2
      omega

/-- **An edge between two cuts of the end** that writes only the return slot. -/
theorem end_edge (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtT cd m0 A P g st)
    (h0 : A.rs[0]? = some (17, 2888 + 8)) (H : EndM Q rt S σ0 T pool wp cell sc a cd tb m0 rem g st.data) {lf : Leaf}
    {t : Tgt} (hn : t.nb = [])
    (hstop : lf.stop = .at t.e.B.i) (hok : edgeT A limZ t lf.S = true) (ho : ∀ p ∈ σB t.e lf.S, 272 ≤ p.1)
      (hl : lf.Holds (A.envAt cd g st.data) cd st1)
    (hfr : Kept st.data.dmem st1.data.dmem → Fresh2 m0 st1.data (fun _ ↦ True) t.e.B
    (gOf (σB t.e lf.S) (A.envAt cd g st.data))
      (pB (σB t.e lf.S) [] A t.e.B))
    (hna : ∀ q ∈ t.na, q.1.eval (t.e.B.envAt cd (gOf (σB t.e lf.S) (A.envAt cd g st.data)) st1.data) =
      (t.e.B.envAt cd (gOf (σB t.e lf.S) (A.envAt cd g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtT cd m0 t.e.B (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 rem) (gOf (σB t.e lf.S) (A.envAt cd g st.data)) st1 :=
        by
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hstop] at hpc
  obtain ⟨fr, l, σ, hp, HE, hw, hmv⟩ := H
  have he : ∀ j < 272, gOf (σB t.e lf.S) (A.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low ho _ hj
  refine hA.edge hm hpc hok (hfr (hm.kept_ro hA.wf)) hna (fun q hq ↦ by rw [hn] at hq; exact absurd hq List.not_mem_nil)
      fun hk hso hdf ↦ ?_
  have hW : ∀ q, InLim (A.envAt cd g st.data) limZ q → Fragment.InFrag m0 2888 q ∧ q.toNat < (rspOf m0).toNat :=
      fun q hq ↦ limZ_below h hA h0 hq
  refine ⟨fr, l, σ, hp, HE.next (xs := []) (ys := []) (fun j hj ↦ he j (by omega)) (he 214 (by decide))
      (hdf.trans HE.base.1)
    (HE.past.own_write h hS8 (fun _ h ↦ h) (fun _ h ↦ h.elim) hk hso fun q hq ↦ .inl (hW q hq).1)
    fun x hx0 hf hxl _ ↦ ⟨hf.1, fun q hq ↦ hso q fun hi ↦ ?_⟩, hw.congr he, fun i hi ↦
        (hso _ fun hx ↦ ?_).trans (hmv i hi)⟩
  · obtain ⟨i, hi', rfl⟩ := inRange_eq hq
    exact (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T)
        (hf.2.2.2.2 i hi'))).1 (hW _ hi).1
  · have := (hW _ hx).2
    have := (frame_up h (i := 480 + i) (by omega)).2
    omega

end

end

#guard_axioms ProverAsm.Layout.X64.Build.Back.rem_free

end ProverAsm.Layout.X64.Build.Back
