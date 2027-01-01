module

public import ProverX64V3Clmul.Whir.RunReplica.Checks
public import ProverX64V3Clmul.Whir.RunReplica.Contract
public import ProverX64V3Clmul.Whir.ChunkWalk.Table

/-!
# `run_replica`: from the entry to the rows

- `conOk`: the cuts' constant regions are bytes that the call reads. `Bs`: the call's arguments.
- `enterAt`: the prologue, which aligns RSP. `toRows`: the division of the tile's length, up to the first row.
- `Wk`: what a row's start knows.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.SumStrips ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of ofNat_inj conds_mem ev_eq ev_ult ev_ptr add64 sub64 mul64 and64 or64 shr64 shl64 words_ok wordAt_of
  wordAt_of_bytes align_eval tab_words gOf_low leafAt)
open ProverAsm.Field.Lanes (tab0 tab1)

@[expose] public section

/-- **The call's arguments.** -/
structure Bs (R : RepAt) (D : SumData) (rep : Nat) (g : Nat → BitVec 64) : Prop where
  g2 : g 2 = BitVec.ofNat 64 rep
  g3 : g 3 = BitVec.ofNat 64 (D.rows * 16)
  g4 : g 4 = R.tile

/-- The words after the copy of the rows. -/
abbrev w0 (D : SumData) (c rep : Nat) : Nat → BitVec 64 := tw (rowsT D.occ D.stage D.rows c rep (Array.replicate (D.rows * 16) 0))

/-- **At the start of row `r`.** -/
structure Wk (R : RepAt) (D : SumData) (c rep r : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends Bs R D rep g where
  lt : r < D.rows
  g50 : g 50 = BitVec.ofNat 64 r
  g51 : g 51 = BitVec.ofNat 64 ((D.rows - r) * 16)
  g52 : g 52 = R.tile + BitVec.ofNat 64 (384 * r)
  g57 : g 57 = R.A.occB + BitVec.ofNat 64 (rep * D.rows + r)
  done : TW R (w0 D c rep) (48 * r) d

end

public section

theorem reg_of {X : BitVec 64 → Prop} {b : BitVec 64} {n : Nat} (hN : NoWrap b n) (hn : 0 < n) (h : ∀ q, InRange b n q → X q) : Reg X b n :=
  ⟨hN, hn, fun i hi ↦ h _ (by rw [inRange_iff hN, ChunkWalk.toNat_off hN hi]; omega)⟩

variable {R : RepAt} {D : SumData} {c rep : Nat} {m0 : MachineData} {S : Nat}

section
variable [Kraken.Labels]

theorem tabN {d : DataMem} {l : Label} (t : TabAt d l tab32) : NoWrap (addrOf l) 32 ∧ (addrOf l).toNat % 32 = 0 := by
  have h := t.2
  rw [show tab32.length = 32 from rfl] at h
  have := (addrOf l).isLt
  exact ⟨by unfold NoWrap; omega, h⟩

/-- **The table's four words.** -/
theorem tab32_words {d : DataMem} {l : Label} (t : TabAt d l tab32) :
    ∀ w < 4, WordAt d (addrOf l + BitVec.ofNat 64 (8 * w)) 8 ([tab0, tab1, tab0, tab1].getD w 0) := fun w hw ↦ by
  have hb : ∀ i < 32, d.get? (addrOf l + BitVec.ofNat 64 i) = some (tab32.getD i 0) := fun i hi ↦ by
    rw [t.1 i hi, List.getD_eq_getElem _ _ (show i < tab32.length from hi)]; rfl
  have hv : ∀ w < 4, ∀ i < 8, tab32.getD (8 * w + i) 0 = byteOf (BitVec.ofNat 64 ([tab0, tab1, tab0, tab1].getD w 0)) i := by decide +kernel
  have hv' : ∀ w < 4, (BitVec.ofNat 64 ([tab0, tab1, tab0, tab1].getD w 0)).toNat = [tab0, tab1, tab0, tab1].getD w 0 := by decide +kernel
  rw [← hv' w hw]
  refine wordAt_of_bytes fun i hi ↦ ?_
  rw [add_ofNat_add, hb _ (by omega), hv w hw i hi]

/-- **The bases of the cuts' regions are bytes that the call reads.** -/
theorem conOk {d : DataMem} (h : RepInv R D c d) (p : Nat) : ConOk (Cx R D m0 S) (L p) (Gj R D c) := by
  have pl := h.place
  have w := pl.words
  have v := pl.vecs
  have n18 := (tabN h.src.tab).1
  intro r hr
  rw [show (L p).ro = [(20, 64), (21, 8), (22, 24), (23, 8), (24, 24), (25, 8), (26, 8), (27, 8), (28, 24), (29, 8), (30, 24), (31, 24), (18, 32), (19, 8)] from rfl] at hr
  have W : ∀ a ∈ [R.A.rowsP, R.A.stripP, R.A.keepP, R.A.kP, R.A.repP, R.A.keptP, R.A.winP, R.A.kl], Reg (repFix R D) a 8 := fun a ha ↦
    reg_of (w a ha) (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inl ⟨a, ha, hq⟩))))
  have V : ∀ a ∈ [R.A.occV, R.A.stageV, R.A.lay, R.A.planV, R.A.endsV], Reg (repFix R D) a 24 := fun a ha ↦
    reg_of (v a ha) (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inl ⟨a, ha, hq⟩)))))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, (show _ < 47 by decide), ?_⟩
  · exact reg_of h.envN (by decide) fun q hq ↦ .inl hq
  · exact W R.A.stripP (by simp)
  · exact V R.A.occV (by simp)
  · exact W R.A.rowsP (by simp)
  · exact V R.A.stageV (by simp)
  · exact W R.A.keepP (by simp)
  · exact reg_of h.cN (by decide) fun q hq ↦ .inr (.inl hq)
  · exact W R.A.kP (by simp)
  · exact V R.A.lay (by simp)
  · exact W R.A.kl (by simp)
  · exact V R.A.planV (by simp)
  · exact V R.A.endsV (by simp)
  · exact reg_of n18 (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))))
  · exact reg_of h.gotN (by decide) fun q hq ↦ .inr (.inr (.inl hq))

end

/-- A word rounded down to a multiple of `32`. -/
theorem and_32 (v : BitVec 64) : v &&& BitVec.ofNat 64 (2 ^ 64 - 32) = (v >>> 5) <<< 5 := by
  have h : ∀ i : Fin 64, (BitVec.ofNat 64 (2 ^ 64 - 32)).getLsbD i.val = decide (5 ≤ i.val) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, h ⟨i, hi⟩, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h5 : 5 ≤ i
  · simp [hi, h5, show ¬ i < 5 by omega, Nat.add_sub_cancel' h5]
  · simp [h5, show i < 5 by omega]

/-- RSP rounded down: the frame's bytes below the saved registers, without the padding. -/
theorem round32 {b : BitVec 64} {p : Nat} (hp : p < 32) (hb : (b.toNat + 552) % 32 = 0) (hN : b.toNat + 552 + p < 2 ^ 64) :
    (b + BitVec.ofNat 64 (552 + p)) &&& BitVec.ofNat 64 (2 ^ 64 - 32) = b + BitVec.ofNat 64 552 := by
  have e1 : (b + BitVec.ofNat 64 (552 + p)).toNat = b.toNat + 552 + p := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (b + BitVec.ofNat 64 552).toNat = b.toNat + 552 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_toNat_eq
  rw [and_32, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, e1, e2, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

section
variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {g : Nat → BitVec 64} {st : MachineState} {b : Bool}

omit [Host] in
theorem sCut {L : Lay} {i : Nat} {rx own : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {vregs : List (RegMm × List Sym)} {words : List Write}
    {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)} : Shape L rx own (L.cut i rx own regs vregs words al bd) := Lay.cut_shape ..

omit [Host] in
theorem sW (p : Nat) : Shape (L p) [(57, 1)] [(52, 384)] (cW p) := ⟨rfl, rfl, rfl, rfl⟩

omit [Host] in
/-- No own regions. -/
theorem noOwn {x : Fx} {g : Nat → BitVec 64} : OwnOk x [] g := ⟨by simp, .nil⟩

omit [Host] in
/-- Where a leaf's check lets only cuts pass. -/
theorem at_of {q : Nat → Bool} {lf : Leaf} (h : (match lf.stop with | .at i => q i | _ => false) = true) : ∃ i, lf.stop = .at i ∧ q i = true := by
  split at h
  · rename_i i hs; exact ⟨i, hs, h⟩
  · cases h

/-- **The padding of the frame**, from the caller's RSP. -/
def padOf (m0 : MachineData) : Bool := (rspOf m0).toNat % 32 != 24

omit [Host] in
theorem pad_eq {F : Nat} {x : Fx} (h : Ok F x) (hF : F = 600 + pd (padOf x.m0)) (h16 : (rspOf x.m0).toNat % 16 = 8) {g : Nat → BitVec 64} (hf : Fixed x.m0 F g) :
    ((g 17).toNat + 552) % 32 = 0 ∧ (g 17).toNat + 608 + pd (padOf x.m0) ≤ 2 ^ 64 ∧ pd (padOf x.m0) < 32 ∧ (g 17).toNat % 16 = 8 := by
  have h1 := h.fb hf
  have h2 := h.rsp
  by_cases hc : (rspOf x.m0).toNat % 32 = 24
  · have e : pd (padOf x.m0) = 8 := by simp [pd, padOf, hc]
    rw [e] at hF ⊢; omega
  · have e : pd (padOf x.m0) = 24 := by simp [pd, padOf, hc]
    rw [e] at hF ⊢; omega

/-- **The entry**: the prologue, up to the cut whose RSP is a place of the frame. -/
theorem enterAt (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx R D m0 S).Rd (Cx R D m0 S).Wr Host.exe s P → tr s P) (hb : padOf m0 = b)
    (h : Ok (L (pd b)).F (Cx R D m0 S)) (hi : RepInv R D c m0.dmem) (h16 : (rspOf m0).toNat % 16 = 8)
    (r1 : reg m0 .rdi = R.env) (r2 : reg m0 .rsi = R.tile) (r3 : reg m0 .rdx = BitVec.ofNat 64 (D.rows * 16)) (r4 : reg m0 .rcx = BitVec.ofNat 64 rep) :
    Eventually tr (fun st ↦ ∃ g, At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cP (pd b))
      (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) fun g _ ↦ Bs R D rep g) g st) ⟨m0, Host.addrOf k⟩ := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hf := g0_fixed (Cx R D m0 S) (L (pd b)).F (Gj R D c)
  have z : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ BitVec.add_zero b
  have n {v : Nat} {b : BitVec 64} (h : WordAt m0.dmem b 8 v) : (BitVec.ofNat 64 v).toNat = v := toNat_ofNat_of (ChunkWalk.word_lt h)
  have src := hi.src
  have ht := tab32_words src.tab
  have v5 : g0 (Cx R D m0 S) (L (pd b)).F (Gj R D c) 5 = R.env := (hf.regs .rdi).trans r1
  have v4 : g0 (Cx R D m0 S) (L (pd b)).F (Gj R D c) 4 = R.tile := (hf.regs .rsi).trans r2
  have v3 : g0 (Cx R D m0 S) (L (pd b)).F (Gj R D c) 3 = BitVec.ofNat 64 (D.rows * 16) := (hf.regs .rdx).trans r3
  have v2 : g0 (Cx R D m0 S) (L (pd b)).F (Gj R D c) 2 = BitVec.ofNat 64 rep := (hf.regs .rcx).trans r4
  have hlabs : ∀ g d, (∀ j, 18 ≤ j → j < 47 → g j = Gj R D c j) → ∀ r ∈ (cP0 (pd b)).labels, ((cP0 (pd b)).envAt k g d).base r.2 = (Kraken.Labels.label! r.1).toBitVec := by
    intro g d hg r hr
    rw [show (cP0 (pd b)).labels = [(".LCPI695_0", 13), (gotLabel "memcpy", 14)] from rfl] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hg 18 (by decide) (by decide)
    · exact hg 19 (by decide) (by decide)
  have hE := enter (al := []) (bd := []) (k := k) h hC (words_ok ?_) ?_ (by simp) (by simp)
  · refine walkAt hl hp h hC sCut hE (by simp) noOwn (wE b) (fun lf hk ↦ ?_) fun lf st' hk hm hc hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    · obtain ⟨i, hs, hk⟩ := at_of hk
      have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨rfl, hk⟩ := hk
      have h1 := step (P' := fun g _ ↦ Bs R D rep g ∧ g 48 = g 17 + BitVec.ofNat 64 8 ∧ g 5 = R.env) h hC hE sCut noOwn (B := cP0 (pd b)) (rx := []) (own := [])
        sCut hm hpc hk (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun _ ↦ ⟨⟨v2, v3, v4⟩, ?_, v5⟩
      · refine .done _ ⟨_, weaken (reAt h1 (regs := (cP (pd b)).regs) (al := []) rfl rfl (hlabs _ _ h1.p.con) ?_ (by simp)) fun q ↦ q.1⟩
        have hr := h1.m.regs
        have hP := h1.p.p
        have hE := h1.p.con 20 (by decide) (show 20 < 47 by decide)
        intro q hq
        have hq : q ∈ [(Reg64.rsp, Sym.ptr 0 8), (.rbp, .ptr 0 (592 + pd b)), (.rcx, .var 2), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .ptr 1 0)] := hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ((hr .rsp _ rfl).trans hP.2.1).trans rfl
        · exact hr .rbp _ rfl
        · exact hr .rcx _ rfl
        · exact hr .rdx _ rfl
        · exact hr .rsi _ rfl
        · exact (((hr .rdi _ rfl).trans hP.2.2).trans hE.symm).trans ((z _).symm.trans rfl)
      · obtain ⟨p1, p2, p3, -⟩ := pad_eq h (by rw [hb]; rfl) h16 hf
        rw [hb] at p2 p3
        show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 ((552 + pd b : Nat) : Int)).eval _) (BitVec.ofNat 64 (2 ^ 64 - 32))) (BitVec.ofNat 64 544) = _
        rw [ev_ptr, sub64, and64]
        have := round32 p3 p1 (by omega)
        have e : ∀ x : BitVec 64, x + BitVec.ofNat 64 552 - BitVec.ofNat 64 544 = x + BitVec.ofNat 64 8 := fun x ↦ by bv_omega
        exact (congrArg (· - BitVec.ofNat 64 544) this).trans (e _)
  · have e := hi.env
    have nu := src.nums
    have ve := src.vecs
    have la := src.lay
    rw [show (L (pd b)).words = (L 8).words from rfl]
    simp only [L, List.forall_mem_cons]
    refine ⟨⟨trivial, wordAt_of (e 0 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 1 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 2 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 3 _ rfl) rfl ?_⟩,
      ⟨trivial, wordAt_of (e 4 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 5 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 6 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 7 _ rfl) rfl ?_⟩,
      ⟨trivial, wordAt_of (nu (R.A.stripP, 16) (by simp)) (z _) rfl⟩,
      ⟨trivial, wordAt_of (ve (R.A.occV, R.A.occB, D.occ.size) (by simp)).2.1 rfl rfl⟩, ⟨trivial, wordAt_of (ve (R.A.occV, R.A.occB, D.occ.size) (by simp)).2.2 rfl (n (ve (R.A.occV, R.A.occB, D.occ.size) (by simp)).2.2)⟩,
      ⟨trivial, wordAt_of (nu (R.A.rowsP, 2 ^ D.k) (by simp)) (z _) (n (nu (R.A.rowsP, 2 ^ D.k) (by simp)))⟩,
      ⟨trivial, wordAt_of (ve (R.A.stageV, R.A.stageB, D.stage.size) (by simp)).2.1 rfl rfl⟩, ⟨trivial, wordAt_of (ve (R.A.stageV, R.A.stageB, D.stage.size) (by simp)).2.2 rfl (n (ve (R.A.stageV, R.A.stageB, D.stage.size) (by simp)).2.2)⟩,
      ⟨trivial, wordAt_of (nu (R.A.keepP, 2 ^ D.k * 1024) (by simp)) (z _) (n (nu (R.A.keepP, 2 ^ D.k * 1024) (by simp)))⟩,
      ⟨trivial, wordAt_of hi.c (z _) (n hi.c)⟩, ⟨trivial, wordAt_of (nu (R.A.kP, D.k) (by simp)) (z _) (n (nu (R.A.kP, D.k) (by simp)))⟩,
      ⟨trivial, wordAt_of la.1 (z _) ?_⟩, ⟨trivial, wordAt_of la.2.1 rfl ?_⟩, ⟨trivial, wordAt_of la.2.2 rfl ?_⟩,
      ⟨trivial, wordAt_of (nu (R.A.kl, D.k) (by simp)) (z _) (n (nu (R.A.kl, D.k) (by simp)))⟩,
      ⟨trivial, wordAt_of (ve (R.A.planV, R.A.planB, D.steps.flatten.length) (by simp)).2.1 rfl rfl⟩, ⟨trivial, wordAt_of (ve (R.A.planV, R.A.planB, D.steps.flatten.length) (by simp)).2.2 rfl (n (ve (R.A.planV, R.A.planB, D.steps.flatten.length) (by simp)).2.2)⟩,
      ⟨trivial, wordAt_of (ve (R.A.endsV, R.A.endsB, D.steps.length + 1) (by simp)).2.1 rfl rfl⟩, ⟨trivial, wordAt_of (ve (R.A.endsV, R.A.endsB, D.steps.length + 1) (by simp)).2.2 rfl (n (ve (R.A.endsV, R.A.endsB, D.steps.length + 1) (by simp)).2.2)⟩,
      ⟨trivial, wordAt_of (ht 0 (by decide)) rfl ?_⟩, ⟨trivial, wordAt_of (ht 1 (by decide)) rfl ?_⟩, ⟨trivial, wordAt_of (ht 2 (by decide)) rfl ?_⟩,
      ⟨trivial, wordAt_of (ht 3 (by decide)) rfl ?_⟩, ⟨trivial, wordAt_of hi.got (z _) rfl⟩, fun _ hw ↦ by cases hw⟩ <;>
      first | (refine congrArg BitVec.toNat (ev_ptr.trans ?_); exact z _) | (show (BitVec.ofNat 64 _).toNat = _; decide +kernel)
  · intro r hr
    have hr : r ∈ [(".LCPI695_0", 13), (gotLabel "memcpy", 14)] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl

/-! ## The regions of a row -/

omit [Host] in
/-- A part of a range. -/
theorem reg_sub {X : BitVec 64 → Prop} {b : BitVec 64} {N o n : Nat} (hN : NoWrap b N) (ho : o + n ≤ N) (hn : 0 < n) (h : ∀ q, InRange b N q → X q) :
    Reg X (b + BitVec.ofNat 64 o) n := by
  unfold NoWrap at hN
  have e : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by unfold NoWrap; rw [e]; omega, hn, fun i hi ↦ h _ ?_⟩
  rw [add_ofNat_add, inRange_iff hN, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The window's byte of `occupied`, and the row of the tile. -/
theorem rowReg [Kraken.Labels] {m0 : MachineData} {d : DataMem} {r : Nat} (hi : RepInv R D c d) (hN : Nums D c rep) (hr : r < D.rows) {g : Nat → BitVec 64}
    (g52 : g 52 = R.tile + BitVec.ofNat 64 (384 * r)) (g57 : g 57 = R.A.occB + BitVec.ofNat 64 (rep * D.rows + r)) :
    (∀ p ∈ [(57, 1)], Reg (Cx R D m0 S).Fix (g p.1) p.2) ∧ OwnOk (Cx R D m0 S) [(52, 384)] g := by
  have ho := hN.occ
  constructor
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    show Reg (repFix R D) (g 57) 1
    rw [g57]
    exact reg_sub hi.place.occ (by omega) (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  · refine ⟨fun p hp ↦ ?_, List.pairwise_singleton ..⟩
    rw [List.mem_singleton] at hp
    subst hp
    show Reg (repOwn R D) (g 52) 384
    rw [g52]
    exact reg_sub hi.tileN (by omega) (by decide) fun q hq ↦ hq

omit [Host] in
theorem rowAl [Host] {r p : Nat} {g : Nat → BitVec 64} {m1 : MachineData} {kk : Nat} (g2 : g 2 = BitVec.ofNat 64 rep)
    (g38 : g 38 = BitVec.ofNat 64 D.rows) (g32 : g 32 = R.A.occB) (g50 : g 50 = BitVec.ofNat 64 r) (g57 : g 57 = R.A.occB + BitVec.ofNat 64 (rep * D.rows + r)) :
    ∀ q ∈ (cW p).aliases, q.1.eval ((cW p).envAt kk g m1) = ((cW p).envAt kk g m1).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have hq : q ∈ [(Sym.bin .add .W64 (.var 32) (.bin .add .W64 rowsW.firstW (.var 50)), 15, (0 : Int)), (.var 52, 16, 0)] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (g 32) (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 38) (g 2)) (g 50)) = g 57 + 0#64
    rw [add64, add64, mul64, g2, g38, g32, g50, g57, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.add_zero, Nat.mul_comm]
  · exact (BitVec.add_zero _).symm

/-! ## To the rows -/

section
variable (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx R D m0 S).Rd (Cx R D m0 S).Wr Host.exe s P → tr s P) (h : Ok (L (pd b)).F (Cx R D m0 S))
  (hi : RepInv R D c m0.dmem) (hN : Nums D c rep)
include hp hl h hi hN

/-- **From the prologue to the first row.** -/
theorem toRows (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cP (pd b))
      (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) fun g _ ↦ Bs R D rep g) g st) :
    Eventually tr (fun st ↦ ∃ g, At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cW (pd b))
      (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (Wk R D c rep 0)) g st) st := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have h0 := hN.rows0
  have h64 : D.rows * 16 < 2 ^ 64 := by
    have := hN.stage; have := hN.stage64
    have e : D.keep = D.rows * 1024 := rfl
    omega
  have hP := hA.p.p
  refine Eventually.bindR (P := fun st ↦ ∃ g a, (a = true → D.rows * 16 < 2 ^ 32) ∧ At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cD a (pd b))
      (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) fun g _ ↦ Bs R D rep g) g st) ?_ fun st1 ⟨g1, a, ha, hA1⟩ ↦ ?_
  · refine walkAt hl hp h hC sCut hA (by simp) noOwn (wP b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with ⟨rfl, hk⟩ | ⟨⟨hk1, rfl⟩, hk⟩
    · exact .done _ ⟨_, false, fun e ↦ (by cases e), step h hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
        fun _ ↦ ⟨hP.g2, hP.g3, hP.g4⟩⟩
    · refine .done _ ⟨_, true, fun _ ↦ ?_, step h hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
        fun _ ↦ ⟨hP.g2, hP.g3, hP.g4⟩⟩
      have hh := conds_mem hcs hk1
      rw [smallS, ev_eq] at hh
      have e : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g 3) (BitVec.ofNat 64 16)) (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 := of_decide_eq_true hh
      rw [or64, shr64 _ (by decide), hP.g3] at e
      have e := congrArg BitVec.toNat e
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, toNat_ofNat_of h64, toNat_ofNat_of (by decide), Nat.shiftRight_eq_div_pow] at e
      have h1 : D.rows * 16 ≤ D.rows * 16 ||| 16 := Nat.left_le_or
      have e : (D.rows * 16 ||| 16) / 2 ^ 32 = 0 := e
      omega
  · refine Eventually.bindR (divFn (B := cQ a (pd b)) (P' := fun g _ ↦ Bs R D rep g ∧ g 61 = BitVec.ofNat 64 0) (D := 16) (N := D.rows * 16) hp hl h hC sCut sCut
      (by rw [show (L (pd b)).ro = (L 8).ro from rfl]; decide) (show 47 ≤ 50 by decide) rfl rfl (by cases a <;> rfl) (iN := 3) (by decide) (div_rows a b) (by decide) (by decide) h64
      (fun e ↦ ⟨by decide, ha e⟩) (fun g d j v hj q ↦ ⟨(setG_ne (by omega)).trans q.g2, (setG_ne (by omega)).trans q.g3, (setG_ne (by omega)).trans q.g4⟩)
      hA1.p.p.g3 (fun g d d' q _ e _ ↦ ⟨q, by rw [e, Nat.mul_mod_left]⟩) hA1) fun st2 ⟨g2, hA2⟩ ↦ ?_
    obtain ⟨hB, g61⟩ := hA2.p.p
    have hc := hA2.p.con
    have g38 : g2 38 = BitVec.ofNat 64 D.rows := hc 38 (by decide) (show 38 < 47 by decide)
    have g32 : g2 32 = R.A.occB := hc 32 (by decide) (show 32 < 47 by decide)
    have e3 : ∀ env : Env, env.vars = g2 → (Sym.bin .sub .W64 (.var 3) (.var 61)).eval env = BitVec.ofNat 64 (D.rows * 16) := fun env e ↦ by
      show BinOp.apply .sub .W64 (env.vars 3) (env.vars 61) = _
      rw [sub64, e, hB.g3, g61]; exact BitVec.sub_zero _
    have c1 : ∀ env : Env, env.vars = g2 → noRowS.eval env = false ∧ rowS.eval env = true := fun env e ↦ by
      have e1 : (SBool.cmp .ult .W64 (.lit 16) (.bin .sub .W64 (.var 3) (.var 61))).eval env = decide (16 < D.rows * 16) := by
        rw [ev_ult, e3 env e, show (Sym.lit 16).eval env = BitVec.ofNat 64 16 from rfl, toNat_ofNat_of h64, toNat_ofNat_of (by decide)]
      have e2 : (SBool.cmp .eq .W64 (.lit 16) (.bin .sub .W64 (.var 3) (.var 61))).eval env = decide (BitVec.ofNat 64 16 = BitVec.ofNat 64 (D.rows * 16)) := by
        rw [ev_eq, e3 env e]; rfl
      refine ⟨?_, ?_⟩
      · show ((!(SBool.cmp .ult .W64 (.lit 16) (.bin .sub .W64 (.var 3) (.var 61))).eval env) &&
          !(SBool.cmp .eq .W64 (.lit 16) (.bin .sub .W64 (.var 3) (.var 61))).eval env) = false
        rw [e1, e2]
        rcases (by omega : D.rows = 1 ∨ 1 < D.rows) with h1 | h1
        · rw [h1]; rfl
        · rw [decide_eq_true (by omega)]; rfl
      · show ((SBool.cmp .ult .W64 (.lit 16) (.bin .sub .W64 (.var 3) (.var 61))).eval env ||
          (SBool.cmp .eq .W64 (.lit 16) (.bin .sub .W64 (.var 3) (.var 61))).eval env) = true
        rw [e1, e2]
        rcases (by omega : D.rows = 1 ∨ 1 < D.rows) with h1 | h1
        · rw [h1]; rfl
        · rw [decide_eq_true (by omega)]; rfl
    refine walkAt hl hp h hC sCut hA2 (by simp) noOwn (wQ a b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with (hk | hk) | ⟨rfl, hk⟩
    · exact absurd ((c1 _ rfl).1.symm.trans (conds_mem hcs hk)) (by decide)
    · exact absurd ((c1 _ rfl).2.symm.trans (conds_mem hcs hk)) (by decide)
    · have q50 : gOf σQ ((cQ a (pd b)).envAt k g2 st2.data) 50 = BitVec.ofNat 64 0 := rfl
      have q52 : gOf σQ ((cQ a (pd b)).envAt k g2 st2.data) 52 = R.tile + BitVec.ofNat 64 (384 * 0) := hB.g4.trans (BitVec.add_zero _).symm
      have q57 : gOf σQ ((cQ a (pd b)).envAt k g2 st2.data) 57 = R.A.occB + BitVec.ofNat 64 (rep * D.rows + 0) := by
        show BinOp.apply .add .W64 (g2 32) (BinOp.apply .mul .W64 (g2 38) (g2 2)) = _
        rw [add64, mul64, g32, g38, hB.g2, ← BitVec.ofNat_mul, Nat.mul_comm, Nat.add_zero]
      obtain ⟨hx, ho⟩ := rowReg (S := S) (m0 := m0) hi hN h0 q52 q57
      exact .done _ ⟨_, step h hC hA2 sCut noOwn (sW _) hm hpc hk (by simp) hx ho (rowAl (D := D) (R := R) hB.g2 g38 g32 q50 q57) (fun _ hq ↦ by cases hq)
        fun _ ↦ ⟨⟨hB.g2, hB.g3, hB.g4⟩, h0, q50, e3 _ rfl, q52, q57, fun i hi ↦ absurd hi (by omega)⟩⟩

end

end

end

end ProverX64V3Clmul.Whir.RunReplica
