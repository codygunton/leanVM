module

public import ProverX64V3Clmul.Whir.FillStrips.Local

/-!
# The sparse transform's first pass: an occupied window's steps, with its three blocks

While a window's steps run, the claim only reads its block `local`. So they are walked as a segment whose read-only bytes are also those of `local`.

- `Fix2`, `AT2`: these bytes, and such a segment at a cut. `cl2`, `sg2`, `tr2`: its claim, its start and its steps. `to2`, `back`: a cut without own regions, from one
  kind of segment to the other.
- `AllE`, `Ctx.run`: a walk from a cut, its edges as a conjunction.
- `Bk`: what the ghosts say of a window with its three blocks. `Mm`: what memory holds of a window, `T` the elements in `data`.
-/

namespace ProverX64V3Clmul.Whir.FnWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (noH leafAt)

/-- `P` holds of all of the list. -/
@[expose] public def AllE {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: l => P a ∧ AllE P l

public section

theorem AllE.mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllE P l → ∀ a ∈ l, P a
  | _ :: _, h, a, ha => (List.mem_cons.1 ha).elim (fun e ↦ e ▸ h.1) (h.2.mem a)

theorem AllE.of {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllE P l
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, .of fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

theorem AllE.app {α : Type} {P : α → Prop} {l l' : List α} (h : AllE P l) (h' : AllE P l') : AllE P (l ++ l') :=
  .of fun a ha ↦ (List.mem_append.1 ha).elim (h.mem a) (h'.mem a)

variable [Host] {x : Fx} {L : Lay} {G : Nat → BitVec 64} {code : List Directive} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}
  {P : (Nat → BitVec 64) → DataMem → Prop} {st : MachineState} {A : Cut2} {rxA ownA : List (Nat × Nat)} {g : Nat → BitVec 64}

/-- What a walk shows of an edge. -/
@[expose] def EdOk (env : Env) (k : Nat) (tr : MachineState → (MachineState → Prop) → Prop) (R : MachineState → Prop) (e : Ed) : Prop :=
  e.stp.RetOk env k ∧ (AllE (fun q ↦ q.1.eval env = q.2) e.cs → ∀ S st', Match env S st'.data → e.chk S = true → e.stp.Ok env k st' → Eventually tr R st')

/-- Edges whose path has a condition that is false. -/
theorem AllE.dead {env : Env} {R : MachineState → Prop} {c : SBool × Bool} : ∀ {es : List Ed}, AllE (fun e ↦ (∃ i, e.stp = .at i) ∧ c ∈ e.cs) es → c.1.eval env = !c.2 → AllE (EdOk env k tr R) es
  | [], _, _ => trivial
  | _ :: _, h, hc => ⟨⟨by obtain ⟨_, e⟩ := h.1.1; rw [e]; trivial, fun hq ↦ by have := (hq.mem _ h.1.2).symm.trans hc; cases h : c.2 <;> rw [h] at this <;> cases this⟩, .dead h.2 hc⟩

/-- **A walk from a cut, by its edges**, each a part of a conjunction. -/
theorem Ctx.run (c : Ctx x L G code k tr) (hsA : Shape L rxA ownA A) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st)
    (hx : ∀ p ∈ rxA, Reg x.Fix (g p.1) p.2) (hw : OwnOk x ownA g) {jt : List (Nat × Nat)} {cuts : List Nat} {dead : List (SBool × Bool)} {es : List Ed}
    (hrun : leafAt (run code jt cuts A.i A.S) (okL dead es) = true) (hd : AllE (fun q ↦ q.1.eval (A.envAt k g st.data) = !q.2) dead) {R : MachineState → Prop}
    (he : AllE (EdOk (A.envAt k g st.data) k tr R) es) : Eventually tr R st :=
  c.go hsA hA hx hw hrun hd.mem (fun e h ↦ (he.mem e h).1) fun e h hq ↦ (he.mem e h).2 (.of hq)

end

end ProverX64V3Clmul.Whir.FnWalk

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off)
open ProverX64V3Clmul.Whir.RunReplica (tw)

@[expose] public section

/-- **What a claim only reads during a window's steps**: also its block `local`. -/
def Fix2 [Kraken.Labels] (A : FillAt) (D : FillData) (b2 : BitVec 64 × Nat) (q : BitVec 64) : Prop := Fixs A D q ∨ InRange b2.1 b2.2 q

abbrev RS2 [Kraken.Labels] (A : FillAt) (D : FillData) (c : Claim) (ids : Prop) (tb : BitVec 64) (b2 : BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  RS A D c ids tb q ∨ InRange b2.1 b2.2 q

/-- **At a cut of a window's steps**, `data` in the block `b1`, `local` in `b2` and `blocks` in `b3`. -/
abbrev AT2 [Host] (A : FillAt) (D : FillData) (c : Claim) (m : MachineData) (S k : Nat) (b : Bool) (b1 b2 b3 : BitVec 64 × Nat) (d : DataMem) (B : Cut2)
    (P : (Nat → BitVec 64) → DataMem → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AS (L (pd b)) (Gj A D) (Fix2 A D b2) (fillW A D c) { m with dmem := d } S k [b3, b1] d B P g st

/-- The steps of such a segment. -/
abbrev Tr2 [Host] (rt : Runtime) (A : FillAt) (D : FillData) (c : Claim) (ids : Prop) (tb : BitVec 64) (m : MachineData) (S : Nat) (b1 b2 b3 : BitVec 64 × Nat) (d : DataMem) :
    MachineState → (MachineState → Prop) → Prop := TrS rt (RS2 A D c ids tb b2) (fillW A D c) { m with dmem := d } S [b3, b1]

/-- **What the ghosts say of a window with its three blocks.** -/
structure Bk (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w : Nat) (g : Nat → BitVec 64) : Prop extends Win c b1 w g where
  g51 : g 51 = b2.1
  g52 : g 52 = b3.1
  g54 : g 54 = BitVec.ofNat 64 (cnt' D w)

/-- **What memory holds of a window**: the strips of the windows before it, and `T` in `data`. -/
structure Mm (A : FillAt) (D : FillData) (c : Claim) (b1 : BitVec 64 × Nat) (w : Nat) (T : Array E) (d : DataMem) : Prop where
  kd : Kd A D c w d
  dw : DW b1 (tw T) d

/-- The position in its window of the nonzero `i` of window `w`. -/
def lp' (D : FillData) (w i : Nat) : Nat := pos D (D.first w + i) - w <<< 10
abbrev lpW (D : FillData) (w i : Nat) : BitVec 64 := BitVec.ofNat 64 (lp' D w i)

/-- **A window's three blocks at the start of its steps**, and the facts of the claim that they need. -/
structure Hd [Kraken.Labels] (A : FillAt) (D : FillData) (c : Claim) (m : MachineData) (S : Nat) (b1 b2 b3 : BitVec 64 × Nat) (w : Nat) (d : DataMem) : Prop where
  clm : Clm A D c m S
  sg : Sg (Fixs A D) (fillW A D c) m S [b3, b2, b1] d
  z1 : b1.2 = 24576
  z2 : b2.2 = 8 * cnt' D w
  z3 : b3.2 = 8 * cnt' D w
  ge : c.start ≤ w
  lt : w < c.stop
  occ : D.occ.getD w false = true
  loc : WA b2.1 (lpW D w) (cnt' D w) d
  top : b3.1.toNat + b3.2 < 2 ^ 64

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w : Nat} {g g' : Nat → BitVec 64}

theorem Bk.of (h : Bk D c b1 b2 b3 w g) (e : ∀ i < 55, g' i = g i) : Bk D c b1 b2 b3 w g' :=
  ⟨h.toWin.of fun i hi ↦ e i (by omega), (e 51 (by decide)).trans h.g51, (e 52 (by decide)).trans h.g52, (e 54 (by decide)).trans h.g54⟩

/-- **The nonzeros do not fill the address space**: a block lies beside them. -/
theorem nzlt' [Kraken.Labels] {bs : List (BitVec 64 × Nat)} (h : Clm A D c m S) (hs : Sg (Fixs A D) (fillW A D c) m S bs d) {b' : BitVec 64 × Nat} (hb : b' ∈ bs) : D.nz.length < 2 ^ 59 := by
  refine Nat.lt_of_le_of_ne h.nzlt fun e ↦ ?_
  obtain ⟨h1, h2⟩ := hs.blk b' hb
  have h3 := hs.pos b' hb
  have hN := h.inv.place.nz
  have h4 : InRange b'.1 b'.2 b'.1 := (inRange_iff h1).2 (by omega)
  refine (h2 _ h4).2.1 (.inl (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
  have := b'.1.isLt
  refine (inRange_iff hN).2 ?_
  unfold NoWrap at hN; rw [e] at hN ⊢; omega

theorem apart_symm {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := by unfold Apart at h ⊢; omega

section
variable [Kraken.Labels]

theorem Hd.cnt (h : Hd A D c m S b1 b2 b3 w d) : w < D.wins ∧ 0 < cnt' D w ∧ cnt' D w ≤ 2 ^ 59 ∧ D.first w < D.first (w + 1) ∧ D.first (w + 1) ≤ D.nz.length := by
  have hw : w < D.wins := by have := h.clm.le; have := h.lt; omega
  have h1 := first_lt h.clm.inv.fit hw h.occ
  have h2 := h.clm.nzlt
  unfold cnt'; omega

theorem Hd.cl2 (h : Hd A D c m S b1 b2 b3 w d) {ids : Prop} {tb : BitVec 64} (b : Bool) :
    Cl (L (pd b)) (Gj A D) (Fix2 A D b2) (fillW A D c) (RS2 A D c ids tb b2) { m with dmem := d } S := by
  have hcl := h.clm.cl (ids := ids) (tb := tb) b
  have hb := (h.sg.blk b2 (by simp)).2
  exact
  { stk := (hcl.ok h.sg).stk
    room := hcl.room
    h16 := hcl.h16
    f16 := hcl.f16
    df := hcl.df
    off := fun q hq ↦ ⟨fun hx ↦ hx.elim (hcl.off q hq).1 fun hx ↦ (hb q hx).2.2.2 hq, (hcl.off q hq).2⟩
    apart := fun q hq ↦ hq.elim (hcl.apart q) fun hx ↦ (hb q hx).2.2.1
    fixMap := fun q hq ↦ hq.elim (fun hx ↦ by show (d.get? q).isSome; rw [h.sg.fix q hx]; exact hcl.fixMap q hx) fun hx ↦ (hb q hx).1
    con := fun p hp ↦ have ⟨h1, h2, h3, h4, h5⟩ := hcl.con p hp; ⟨h1, h2, h3, h4, fun i hi ↦ .inl (h5 i hi)⟩
    rd := fun q hq ↦ hq.elim (fun hx ↦ (hcl.rd q hx).imp_left .inl) fun hx ↦ .inl (.inr hx) }

theorem Hd.sg2 (h : Hd A D c m S b1 b2 b3 w d) : Sg (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d := by
  have hp := h.sg.apart
  have a12 := (List.pairwise_cons.1 hp).1
  have a2 := (List.pairwise_cons.1 (List.pairwise_cons.1 hp).2).1
  have off : ∀ b' ∈ [b3, b1], Apart b'.1 b'.2 b2.1 b2.2 := fun b' hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact a12 b2 (by simp)
    · exact apart_symm (a2 b' (by simp))
  have sub : ∀ b' ∈ [b3, b1], b' ∈ [b3, b2, b1] := fun b' hb ↦ by simp at hb ⊢; rcases hb with h | h <;> simp [h]
  exact
  { fix := fun _ _ ↦ rfl
    stk := h.sg.stk
    out := h.sg.out
    blk := fun b' hb ↦ by
      obtain ⟨h1, h2⟩ := h.sg.blk b' (sub b' hb)
      refine ⟨h1, fun q hq ↦ ⟨(h2 q hq).1, fun hf ↦ hf.elim (h2 q hq).2.1 fun hx ↦ ?_, (h2 q hq).2.2⟩⟩
      have e1 := (inRange_iff h1).1 hq
      have e2 := (inRange_iff (h.sg.blk b2 (by simp)).1).1 hx
      have := off b' hb
      unfold Apart at this; omega
    pos := fun b' hb ↦ h.sg.pos b' (sub b' hb)
    apart := by
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]
      exact a12 b1 (by simp)
    ret := rfl }

end

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k : Nat} {st : MachineState} {B : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop}

/-- **A walk of a window's steps is one of the claim's segment.** -/
theorem run2 {R : MachineState → Prop} (h : Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) R st) : Eventually (TrS rt (RS A D c ids tb) (fillW A D c) m S [b3, b2, b1]) R st := by
  have blk : ∀ q, InWords [b3, b1] q → InWords [b3, b2, b1] q := fun q ⟨b', hb, hq⟩ ↦ ⟨b', by simp at hb ⊢; rcases hb with h | h <;> simp [h], hq⟩
  refine Eventually.of_imp (fun s P h ↦ runStepIn_mono (fun q hq ↦ ?_) (fun q hq ↦ ?_) h) h
  · rcases hq with (hq | hq) | hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inr (.inr (.inr ⟨b2, by simp, hq⟩)))
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr (blk q hq))))
  · rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (blk q hq))

theorem Hd.ctx (h : Hd A D c m S b1 b2 b3 w d) (hp : Placed code k) (b : Bool) : Ctx (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) (L (pd b)) (Gj A D) code k
    (Tr2 rt A D c ids tb m S b1 b2 b3 d) := (h.cl2 b).ctx h.sg2 hp

/-- **To the walk of the steps**, from the cut after the `malloc` of `blocks`. -/
theorem Hd.to2 (h : Hd A D c m S b1 b2 b3 w st.data.dmem) (hA : AT A D c m S k b [b3, b2, b1] st.data.dmem B P g st) (hsB : Shape (L (pd b)) [] [] B) (hbo : baseOk (L (pd b)) B = true)
    (hln : ∀ p ∈ B.labels, B.labels.lookup p.1 = some p.2) : AT2 A D c m S k b b1 b2 b3 st.data.dmem B P g st :=
  have hcl := h.cl2 (ids := True) (tb := 0) b
  rebase (x := fxOf (Fixs A D) (fillW A D c) m S [b3, b2, b1] st.data.dmem) (x' := fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := st.data.dmem } S [b3, b1] st.data.dmem)
    (hcl.ok h.sg2) hcl.con hA hsB hbo (fun p hp ↦ hA.m.labels p.1 p.2 (hln p hp)) rfl (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) hA.p.p

/-- **From the walk of the steps**, at a cut without own regions. -/
theorem Hd.back (h : Hd A D c m S b1 b2 b3 w d) (hA : AT2 A D c m S k b b1 b2 b3 d B P g st) (hsB : Shape (L (pd b)) [] [] B) (hbo : baseOk (L (pd b)) B = true)
    (hln : ∀ p ∈ B.labels, B.labels.lookup p.1 = some p.2) :
    Sg (Fixs A D) (fillW A D c) m S [b3, b2, b1] st.data.dmem ∧ AT A D c m S k b [b3, b2, b1] st.data.dmem B P g st := by
  have hcl2 := h.cl2 (ids := True) (tb := 0) b
  have hcl := h.clm.cl (ids := True) (tb := 0) b
  have hok := hcl2.ok h.sg2
  have hP := hA.p
  have hbo' := hbo
  simp only [baseOk, Bool.and_eq_true] at hbo'
  have hr := hok.rsp
  have inS : ∀ i < 8, ((rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i) := fun i hi ↦ toNat_off (n := 8) hr.2 hi
  have hmr : Mapped d (rspOf m) 8 := fun i hi ↦ h.sg.stk _ ((hok.scrR _).2 (by
    rw [inS i hi]; show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8; omega))
  have hw8 : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) = d.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦
    retSlot hok hA hsB (by simpa using hbo'.2) ((hok.scrR _).2 (by rw [inS i hi]; show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8; omega)) fun hs ↦ by
      have h3 := (hok.scr _).1 hs
      rw [inS i hi] at h3
      have h4 : (rspOf m).toNat + i < (rspOf m).toNat := h3.2
      omega
  have hsg : Sg (Fixs A D) (fillW A D c) m S [b3, b2, b1] st.data.dmem :=
  { fix := fun q hq ↦ (hP.fix q (.inl hq)).trans (h.sg.fix q hq)
    stk := fun q hq ↦ hA.kept q (h.sg.stk q hq)
    out := fun q hq ↦ hP.map q (.inl hq)
    blk := fun b' hb ↦ by
      obtain ⟨h1, h2⟩ := h.sg.blk b' hb
      refine ⟨h1, fun q hq ↦ ⟨?_, (h2 q hq).2⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact hP.map q (.inr ⟨b', by simp, hq⟩)
      · have := hP.fix q (.inr hq)
        rw [this]; exact (h2 q hq).1
      · exact hP.map q (.inr ⟨b', by simp, hq⟩)
    pos := h.sg.pos
    apart := h.sg.apart
    ret := ((word_of_wordAt (WordAt.of_agree (d := d) ⟨hmr, rfl⟩ hw8)).trans (word_of_wordAt (d := d) ⟨hmr, rfl⟩).symm).trans h.sg.ret }
  exact ⟨hsg, rebase (x := fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) (x' := fxOf (Fixs A D) (fillW A D c) m S [b3, b2, b1] st.data.dmem)
    (hcl.ok hsg) hcl.con hA hsB hbo (fun p hp ↦ hA.m.labels p.1 p.2 (hln p hp)) rfl (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) hP.p⟩

/-! ## What an edge keeps -/

variable {T : Array E} {d0 d' : DataMem} {env : Env} {lim : List (Nat × Nat × Nat)}

omit [Host] in
/-- A word of a block. -/
theorem in_blk {b' : BitVec 64 × Nat} (hN : NoWrap b'.1 b'.2) {i j : Nat} (hi : 8 * i + 8 ≤ b'.2) (hj : j < 8) :
    InRange b'.1 b'.2 (b'.1 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) ∧ (b'.1 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat = b'.1.toNat + 8 * i + j := by
  have e : (b'.1 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat = b'.1.toNat + 8 * i + j := by rw [add_ofNat_add, toNat_off hN (by omega)]; omega
  exact ⟨by rw [inRange_iff hN, e]; omega, e⟩

omit [Host] in
theorem wa_keep {b' : BitVec 64 × Nat} {f : Nat → BitVec 64} {n : Nat} (h : WA b'.1 f n d0) (hN : NoWrap b'.1 b'.2) (hn : 8 * n ≤ b'.2)
    (hs : ∀ q, InRange b'.1 b'.2 q → d'.get? q = d0.get? q) : WA b'.1 f n d' := fun i hi ↦
  (h i hi).of_agree fun j hj ↦ hs _ (in_blk hN (by omega) hj).1

/-- **An edge that writes the frame and `blocks` at most** keeps the window's memory. -/
theorem Mm.keep (h : Hd A D c m S b1 b2 b3 w d) (hM : Mm A D c b1 w T d0) (hl : ∀ q, InLim env lim q → InRange b3.1 b3.2 q)
    (hs : ∀ q, ¬ scratch m S q → ¬ InLim env lim q → d'.get? q = d0.get? q) : Mm A D c b1 w T d' := by
  have hcl := h.cl2 (ids := True) (tb := 0) false
  obtain ⟨h1, h2⟩ := h.sg2.keep hcl (b := b3) (by simp) hl hs
  have z1 := h.z1
  have hp := h.sg2.pos b1 (by simp)
  refine ⟨hM.kd.of h.clm (Nat.le_of_lt h.lt) h1, wa_keep hM.dw (h.sg.blk b1 (by simp)).1 (by omega) (h2 b1 (by simp) fun e ↦ ?_)⟩
  have := (List.pairwise_cons.1 h.sg2.apart).1 b1 (by simp)
  rw [e] at this hp; unfold Apart at this; omega

/-- An edge that writes the frame only keeps all. -/
theorem keep0 (h : Hd A D c m S b1 b2 b3 w d) (hs : ∀ q, ¬ scratch m S q → ¬ InLim env [] q → d'.get? q = d0.get? q) : Same (fillW A D c) [b3, b1] d0 d' :=
  h.sg2.keep0 (h.cl2 (ids := True) (tb := 0) false) hs

theorem Mm.keep0 (h : Hd A D c m S b1 b2 b3 w d) (hM : Mm A D c b1 w T d0) (hs : ∀ q, ¬ scratch m S q → ¬ InLim env [] q → d'.get? q = d0.get? q) : Mm A D c b1 w T d' :=
  hM.keep h (fun q hq ↦ by obtain ⟨_, h, _⟩ := hq; cases h) hs

/-- The words of `blocks`, past an edge that writes the frame only. -/
theorem blk0 (h : Hd A D c m S b1 b2 b3 w d) {f : Nat → BitVec 64} {n : Nat} (hn : n ≤ cnt' D w) (hW : WA b3.1 f n d0) (hs : ∀ q, ¬ scratch m S q → ¬ InLim env [] q → d'.get? q = d0.get? q) :
    WA b3.1 f n d' :=
  wa_keep hW (h.sg.blk b3 (by simp)).1 (by have := h.z3; omega) fun q hq ↦ FillStrips.keep0 h hs q (.inr ⟨b3, by simp, hq⟩)

end

end

end ProverX64V3Clmul.Whir.FillStrips
