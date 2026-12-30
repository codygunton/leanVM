module

public import ProverAsm.Layout.X64.Build.Back.Fill
public import ProverAsm.Layout.X64.Build.Back.GPow
public import ProverAsm.Layout.X64.Build.Back.EndPost
public import ProverAsm.Layout.X64.Build.Back.BcWalks
public import ProverAsm.Layout.X64.Build.Jobs.Counters.Local

/-!
# The bytecode counters (S5 and D5), 2382 to 2581 (x86-64): the facts

- `C5`: what holds at 2382 and stays: the model, the runtime, the buffers there (`dS`). `I5 m`: a later memory, with the
first `m` slots of the window written.
- `I5.move`: across writes of the frame, of `IN_TASK` and of a slot. `C5.done`: with all slots written, the facts after
the bytecode counters.
- `win4_le`: the window is within `bytecode_count`. `bc_words`: `bytecode_count` in memory.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

@[expose] public section

/-- The word that slot `i` of the window gets: `gpow[bytecode_count[i]]`. -/
noncomputable def valB (a : BuildArgs) (i : Nat) : BitVec 64 :=
    kWord ((gPowers a.run.span).getD (a.bytecodeCount.getD i 0) 0)

/-- **What holds at 2382 and stays**: the ghosts `g0`, the memory `dS`. -/
structure C5 [Host] (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec
    64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64)
    (m0 : MachineData) (κ : Nat) (g0 : Nat → BitVec 64) (dS : MachineData) (wins : Array Win) (b : Bufs) (l : Nat →
    BitVec 64 × Nat) (σ : RtState)
    (ba : BufAddrs) : Prop where
  κ : a.mem.len = 2 ^ κ
  base : BaseK T cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g0 dS
  sbuf : (g0 94, g0 95) = Q
  rows : g0 214 = BitVec.ofNat 64 (nStepsLog a.trace.keccak.size)
  model : ModelAt a (g0 94).toNat wins b
  lens : ∀ c < 4, lenOf wins c = a.mem.len
  past : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l (freed1 a) (fun _ ↦ False) σ dS
  lines : ∀ x ∈ blocksE g0 ba b, ∀ i < T, x ≠ lineBlock (l i)
  bufs : BufMem σ0 m0 a g0 ba (memF a (winsB a wins) b) (winsB a wins) σ dS

/-- **A memory of S5 and D5** from `dS`: the first `m` slots of the window are written. -/
structure I5 [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (tb : BitVec 64)
    (m0 : MachineData) (g0 : Nat → BitVec 64) (dS : MachineData) (wins : Array Win) (b : Bufs) (l : Nat →
    BitVec 64 × Nat) (σ : RtState)
      (ba : BufAddrs)
    (m : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  old : ∀ j < 264, g j = g0 j
  df : d.df = false
  past : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l (freed1 a) (fun _ ↦ False) σ d
  same : ∀ x ∈ blocksE g0 ba (memF a (winsB a wins) b), ∀ q, InRange x.1 x.2 q → ¬ InRange (colOf ba wins 4)
      (8 * lenOf wins 4) q →
    d.dmem.get? q = dS.dmem.get? q
  done : ∀ i < m, WordAt d.dmem (colOf ba wins 4 + BitVec.ofNat 64 (8 * i)) 8 (valB a i).toNat

/-- The window's ghosts: its address when it has a slot, its length, the chunk. -/
structure G5 (wins : Array Win) (ba : BufAddrs) (w : Nat) (g : Nat → BitVec 64) : Prop where
  ptr : lenOf wins 4 ≠ 0 → g 274 = colOf ba wins 4
  len : g 275 = BitVec.ofNat 64 (lenOf wins 4)
  chunk : g 276 = BitVec.ofNat 64 w
  pos : 0 < w
  le : w ≤ max 1 (lenOf wins 4)

end

public section

/-! ## The window's length -/

/-- A window that `carve` placed is a power of two long, its placement's. -/
theorem carve_len {n : Nat} : ∀ {l : List (Nat × Placement)} {wins wins' : Array Win} {p p' : Nat}, carve n l wins p =
    some (wins', p') → ∀ c,
    wins'.getD c Win.empty = wins.getD c Win.empty ∨ ∃ q, (c, q) ∈ l ∧ (wins'.getD c Win.empty).len = 2 ^
        q.variableCount
  | [], _, _, _, _, h, c => by obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); exact .inl rfl
  | (i, q) :: l, wins, wins', p, p', h, c => by
    unfold carve at h
    split at h
    · rcases carve_len h c with h1 | ⟨q', h1, h2⟩
      · by_cases hi : i < wins.size
        · rw [getD_set hi] at h1
          split at h1
          · rename_i hc
            exact .inr ⟨q, by rw [hc]; exact List.mem_cons_self, by rw [h1]⟩
          · exact .inl h1
        · have : wins.set! i ⟨.stack, p, 2 ^ q.variableCount⟩ = wins := by
            rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)]
          exact .inl (this ▸ h1)
      · exact .inr ⟨q', List.mem_cons_of_mem _ h1, h2⟩
    · cases h

theorem mem_placed {pl : List (Option Placement)} {c : Nat} {q : Placement} (h : (c, q) ∈ placedOrder pl) :
    pl.getD c none = some q := by
  unfold placedOrder at h
  rw [List.mem_mergeSort, List.mem_filterMap] at h
  obtain ⟨⟨p, i⟩, h1, h2⟩ := h
  obtain ⟨-, h3, h4⟩ := List.mem_zipIdx h1
  cases p with
  | none => cases h2
  | some p =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
    simp only [Nat.sub_zero, Nat.zero_add] at h3 h4
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, ← h4]
    rfl

/-- **The window is within `bytecode_count`.** -/
theorem win4_le {a : BuildArgs} {n : Nat} {wins : Array Win} {b : Bufs} (hM : ModelAt a n wins b)
    (hW : BytecodeWindowFits a) :
    lenOf wins 4 ≤ a.bytecodeCount.size := by
  obtain ⟨⟨b0, bP, h1, -, -⟩, -, -⟩ := hM
  unfold splitStack at h1
  split at h1
  · rename_i w p hc
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    rcases carve_len hc 4 with h | ⟨q, h2, h3⟩
    · unfold lenOf
      rw [h, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> exact Nat.zero_le _
    · unfold lenOf
      rw [h3]
      exact hW q (mem_placed h2)
  · cases h1

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb
    : BitVec
    64} {sc : Scratches}
    {a : BuildArgs} {cd κ : Nat}
  {m0 dS d d' : MachineData} {g0 g g' : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat}
      {σ : RtState} {ba : BufAddrs}
    {m w : Nat}
  {q : BitVec 64}

theorem C5.blocks (_C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) :
    blocksE g0 ba (memF a (winsB a wins) b) = blocksE g0 ba b := blocksE_same ((SameLen.refl b).memF a _) g0 ba

/-- **The window is in the stack `q`**, a block of the build. -/
theorem C5.col (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) :
    (lenOf wins 4 ≠ 0 → (ba.q, 8 * (g0 94).toNat) ∈ ba.blocks (memF a (winsB a wins) b) ∧
    ba.q.toNat + 8 * (g0 94).toNat ≤ 2 ^ 64 ∧
        (colOf ba wins 4).toNat + 8 * lenOf wins 4 ≤ 2 ^ 64 ∧ (colOf ba wins 4).toNat = ba.q.toNat + 8 *
            (wins.getD 4 Win.empty).off) ∧
      ∀ q, InRange (colOf ba wins 4) (8 * lenOf wins 4) q → InRange ba.q (8 * (g0 94).toNat) q := by
  obtain ⟨-, -, c3⟩ := win_col C.model (c := 4) (by decide)
  obtain ⟨l1, -⟩ := model_len C.model (winsB a wins)
  have hq : (memF a (winsB a wins) b).q.size = (g0 94).toNat := by
    have h0 : SameLen (memF a (winsB a wins) b) (bcF a (winsB a wins) b) := by
      unfold bcF fillBytecode
      exact (SameLen.refl _).writeRun _ _ _
    exact (h0.1 .stack).symm.trans l1
  refine ⟨fun hn ↦ ?_, fun q hx ↦ ?_⟩
  · have hm : (ba.q, 8 * (g0 94).toNat) ∈ ba.blocks (memF a (winsB a wins) b) :=
      List.mem_append_left _ (by rw [hq]; exact List.mem_cons_self)
    have hf := (C.bufs.fresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hm))))
      (by show 0 < 8 * _; omega)).2.2.2.1
    have hf : ba.q.toNat + 8 * (g0 94).toNat ≤ 2 ^ 64 := hf
    have e : (colOf ba wins 4).toNat = ba.q.toNat + 8 * (wins.getD 4 Win.empty).off :=
        NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    exact ⟨hm, hf, by omega, e⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_eq hx
    unfold colOf
    rw [add_ofNat_add]
    exact inR _ (by omega)

/-- The window's length is small. -/
theorem C5.small (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) : lenOf wins 4 ≤ 2 ^ 60 := by
  by_cases h : lenOf wins 4 = 0
  · omega
  · obtain ⟨hm, hq, hc, he⟩ := C.col.1 h
    have hl := C.col.2 _ (inR (colOf ba wins 4) (show 8 * lenOf wins 4 - 1 < 8 * lenOf wins 4 by omega))
    rw [Sym.inRange_iff hq, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at hl
    have hE : (ba.q, 8 * (g0 94).toNat) ∈ blocksE g0 ba (memF a (winsB a wins) b) := List.mem_append_right
      [gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)] hm
    have hb := (C.past.rt.1.2.1.2.2 _ (C.bufs.byte hE (C.col.2 _ (inR _ (show 0 < 8 * lenOf wins 4 by
        omega)))).1).2.2.2.1
    simp only at hb
    omega

/-- A byte of the window: in the block of `q`, loose. -/
theorem C5.colByte (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (hq : InRange (colOf ba wins 4)
    (8 * lenOf wins 4) q) :
    ∃ x ∈ ba.blocks (memF a (winsB a wins) b), x ∈ blocksE g0 ba (memF a (winsB a wins) b) ∧ x ∈ σ.live ∧
        InRange x.1 x.2 q ∧ (σ0.own q ∨ Unm m0 q) :=
      by
  have h0 : lenOf wins 4 ≠ 0 := fun h ↦ by rw [h] at hq; exact absurd hq (Nat.not_lt_zero _)
  have hm := (C.col.1 h0).1
  have hE : (ba.q, 8 * (g0 94).toNat) ∈ blocksE g0 ba (memF a (winsB a wins) b) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
  have := C.col.2 q hq
  exact ⟨_, hm, hE, (C.bufs.byte hE this).1, this, (C.bufs.byte hE this).2.1⟩

/-- **The window's bytes were the runtime's.** -/
theorem C5.loose (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (hq : InRange (colOf ba wins 4)
    (8 * lenOf wins 4) q)
    {fr : List (BitVec 64 × Nat)} : LooseF σ0 T sc fr m0 q := by
  obtain ⟨-, -, -, -, -, ho⟩ := C.colByte hq
  exact looseF_own ho

/-- A block of the build but `q`'s holds no byte of the window. -/
theorem C5.off (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) {x : BitVec 64 × Nat}
    (hx : x ∈ [gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)]) (hq : InRange x.1 x.2 q) :
    ¬ InRange (colOf ba wins 4)
      (8 * lenOf wins 4) q :=
  fun hc ↦ by
    obtain ⟨y, hy, -, -, hin, -⟩ := C.colByte hc
    exact (List.pairwise_append.1 (show ([gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)] ++ ba.blocks
        (memF a (winsB a wins) b)).Pairwise
      BlockApart
      from C.bufs.apart)).2.2 x hx y hy q hq hin

/-- The four blocks stay. -/
theorem I5.keep4 (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (I : I5 rt S σ0 T pool wp cell sc
    a
    tb m0 g0 dS wins b l σ ba m g
    d)
    {x : BitVec 64 × Nat} (hx : x ∈ [gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)])
    (hq : InRange x.1 x.2 q) :
    d.dmem.get? q = dS.dmem.get? q :=
  I.same x (List.mem_append_left (ba.blocks (memF a (winsB a wins) b)) hx) q hq (C.off hx hq)

/-- The start's facts at a later memory. -/
theorem I5.base (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (I : I5 rt S σ0 T pool wp cell sc
    a
    tb m0 g0 dS wins b l σ ba m g
    d) :
    BaseK T cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d :=
  C.base.keep (fun j hj ↦ I.old j (by omega)) (I.df.trans C.base.base.1.symm) fun _ hq ↦ I.keep4 C (by simp) hq

/-- **The facts at the start.** -/
theorem C5.start (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) : I5 rt S σ0 T pool wp cell sc a
    tb
    m0 g0 dS wins b l σ ba 0 g0
    dS :=
  ⟨fun _ _ ↦ rfl, C.base.base.1, C.past, fun _ _ _ _ _ ↦ rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- **Across writes** of the frame, of `IN_TASK` and of slots from `m` on. -/
theorem I5.move (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp
    cell sc a cd tb m0 κ g0 dS wins
    b l σ ba)
    (I : I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m g d) (hm : m ≤ lenOf wins 4) (he : ∀ j < 264, g' j =
    g j) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      InRange (colOf ba wins 4 + BitVec.ofNat 64 (8 * m)) (8 * (lenOf wins 4 - m)) q) : I5 rt S σ0 T pool wp cell sc a
          tb m0 g0 dS wins b l σ ba m g'
        d' := by
  have hsub : ∀ {q}, InRange (colOf ba wins 4 + BitVec.ofNat 64 (8 * m)) (8 * (lenOf wins 4 - m)) q →
      InRange (colOf ba wins 4)
    (8 * lenOf wins 4) q := fun hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    rw [add_ofNat_add]
    exact inR _ (by omega)
  have lo : ∀ {q}, σ0.own q ∨ Unm m0 q → W q → InRange (colOf ba wins 4 + BitVec.ofNat 64 (8 * m))
      (8 * (lenOf wins 4 - m)) q := fun hq hw ↦ by
    have hl := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) hq)
    rcases hW _ hw with hx | hx | hx
    · exact absurd hx hl.1
    · exact absurd hx hl.2.1
    · exact hx
  refine ⟨fun j hj ↦ (he j hj).trans (I.old j hj), hdf.trans I.df, I.past.own_write h hS8 (fun _ h ↦ h) (fun _ h ↦
      h.elim) hk hs fun q hq ↦ ?_,
    fun x hx q hq hn ↦ (hs q fun hw ↦ hn (hsub (lo (C.bufs.byte hx hq).2.1 hw))).trans (I.same x hx q hq hn), fun i hi ↦
      (I.done i hi).of_agree fun j hj ↦ ?_⟩
  · rcases hW q hq with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · obtain ⟨x, -, -, h2, h3, h4⟩ := C.colByte (hsub hx)
      exact .inr (.inr (.inr (.inr ⟨x, h2, h3, looseF_own h4⟩)))
  · rw [add_ofNat_add]
    have hin : InRange (colOf ba wins 4) (8 * lenOf wins 4) (colOf ba wins 4 + BitVec.ofNat 64 (8 * i + j)) :=
        inR _ (by omega)
    obtain ⟨x, -, -, -, -, h4⟩ := C.colByte hin
    refine hs _ fun hw ↦ ?_
    obtain ⟨j', hj', e⟩ := inRange_eq (lo h4 hw)
    have hc := (C.col.1 (by omega)).2.2.1
    have e := congrArg BitVec.toNat e
    rw [add_ofNat_add, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by
        omega)] at e
    omega

/-- **A new start** at a later memory with no slot written. -/
theorem C5.restart (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (I : I5 rt S σ0 T pool wp cell
    sc
    a tb m0 g0 dS wins b l σ ba 0
    g d) :
    C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g d wins b l σ ba := by
  obtain ⟨hq, hcl⟩ := memF_clear C.κ C.model C.lens
  refine ⟨C.κ, I.base C, by rw [I.old 94 (by decide), I.old 95 (by decide)]; exact C.sbuf,
    (I.old 214 (by decide)).trans C.rows,
    by rw [I.old 94 (by decide)]; exact C.model, C.lens, I.past, fun x hx ↦ C.lines x ?_, ?_⟩
  · unfold blocksE gbOf at hx ⊢
    rwa [I.old 22 (by decide), I.old 26 (by decide), I.old 98 (by decide), I.old 99 (by decide), I.old 173 (by decide)]
        at hx
  · exact wins_done (cs := (· = 4)) (wins := wins) hq (fun c hc ↦ by subst hc; exact (win_col C.model (by decide)).2)
      (fun c hc ↦ by subst hc; exact hcl) C.bufs
      (Bufs.Stage.refl _ _) I.past.rt.1.2.1 (fun x hx hx0 ↦ (C.bufs.fresh x hx hx0).1) (fun j hj ↦ I.old j (by omega))
      fun x hx q hq hn ↦ I.same x hx q hq fun h ↦ hn ⟨4, rfl, h⟩

/-- **All slots written**: the facts after the bytecode counters, for a later runtime `σ'` with the lines `l'`. -/
theorem C5.done (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (he : ∀ j < 264, g j = g0 j)
    (hdf : d.df = false) {σ' : RtState}
    {l' : Nat → BitVec 64 × Nat} (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l' (freed1 a)
    (fun _ ↦ False) σ' d)
    (hlv : ∀ x ∈ blocksE g0 ba b, 0 < x.2 → x ∈ σ'.live) (hln : ∀ x ∈ blocksE g0 ba b, ∀ i < T, x ≠ lineBlock (l' i))
    (hs : ∀ x ∈ blocksE g0 ba (memF a (winsB a wins) b), ∀ q, InRange x.1 x.2 q → ¬ InRange (colOf ba wins 4)
    (8 * lenOf wins 4) q →
      d.dmem.get? q = dS.dmem.get? q)
    (hw : ∀ i < lenOf wins 4, WordAt d.dmem (colOf ba wins 4 + BitVec.ofNat 64 (8 * i)) 8 (valB a i).toNat) :
    BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (bcF a) (freed1 a) g d := by
  have hB : BaseK T cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d := C.base.keep (fun j hj ↦ he j (by omega))
      (hdf.trans C.base.base.1.symm)
    fun q hq ↦ hs _ (List.mem_append_left (ba.blocks (memF a (winsB a wins) b)) (show gbOf g0 ∈
      [gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)] by simp)) q hq
      (C.off (by simp) hq)
  refine ⟨hB, by rw [he 94 (by decide), he 95 (by decide)]; exact C.sbuf,
    (he 214 (by decide)).trans C.rows, wins, b, l', σ', ba, by rw [he 94 (by decide)]; exact C.model, P,
      fun x hx ↦ hln x ?_, ?_⟩
  · unfold blocksE gbOf at hx ⊢
    rwa [he 22 (by decide), he 26 (by decide), he 98 (by decide), he 99 (by decide), he 173 (by decide)] at hx
  · exact bc_done C.κ C.model C.lens C.bufs P.rt.1.2.1 (fun x hx ↦ hlv x (C.blocks ▸ hx)) (fun j hj ↦ he j (by omega))
      hs hw

/-- `bytecode_count` in memory: its buffer and length in the execution, its words, off the frame and `IN_TASK`. -/
theorem bc_words (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {l' : Nat → BitVec 64 ×
    Nat} {σ' : RtState}
    {fr : List (BitVec 64 × Nat)} (f1 : ∀ b ∈ fr, b ∈ a.taken)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l' fr (fun _ ↦ False) σ' d) :
    ∃ p, (∀ {v : Nat × Nat}, UsizeAt m0.dmem (off (off (proveBuildLoc.exec m0) 56) v.1) v.2 → v.1 + 8 ≤ 224 →
        UsizeAt d.dmem
      (off (off (proveBuildLoc.exec m0) 56) v.1) v.2) ∧
      Vec32At d.dmem (off (off (proveBuildLoc.exec m0) 56) 192) p a.bytecodeCount.size ∧
      (∀ i (hi : i < a.bytecodeCount.size), U32At d.dmem (off p (4 * i)) a.bytecodeCount[i]) ∧
      (0 < a.bytecodeCount.size → ∃ x ∈ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56), ∀ q, InRange p
          (4 * a.bytecodeCount.size) q →
        InRange x.1 x.2 q) ∧
      NoWrap p (4 * a.bytecodeCount.size) := by
  obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, ⟨p, ⟨cap, c0, c1, c2, c3⟩, c4⟩, -⟩, -⟩ := h.args.1
  have mv : ∀ {v : Nat × Nat}, UsizeAt m0.dmem (off (off (proveBuildLoc.exec m0) 56) v.1) v.2 → v.1 + 8 ≤ 224 →
      UsizeAt d.dmem (off (off (proveBuildLoc.exec m0) 56) v.1) v.2 := fun {v} hv hb ↦
    ProverAsm.Bus.X64.UsizeAt.of_eq hv fun i hi ↦ by
      rw [off_off, off, add_ofNat_add]
      exact exec_same h hS8 f1 P (by omega)
  have hin : 0 < a.bytecodeCount.size → (p, 4 * cap) ∈ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) := fun h0 ↦
      by
    refine List.mem_append_right _ ?_
    rw [ownedBlock_of c0 c1, ite_eq_right (by omega)]
    exact List.mem_singleton_self _
  refine ⟨p, fun hv hb ↦ mv hv hb, ⟨cap, mv (v := (192, cap)) c0 (by show 192 + 8 ≤ 224; decide), ?_, ?_, c3⟩,
      fun i hi ↦
    (c4 i hi).of_agree fun j hj ↦ ?_, fun h0 ↦ ⟨_, hin h0, fun q hq ↦ ?_⟩, ?_⟩
  · rw [off_off] at c1 ⊢
    exact mv (v := (200, p.toNat)) c1 (by show 200 + 8 ≤ 224; decide)
  · rw [off_off] at c2 ⊢
    exact mv (v := (208, a.bytecodeCount.size)) c2 (by show 208 + 8 ≤ 224; decide)
  · rw [off, add_ofNat_add]
    exact ((end_tbs h hS8 f1 P (hin (by omega))).2 _ (inR _ (by have := c3.1; omega))).1
  · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    exact inR _ (by have := c3.1; omega)
  · by_cases h0 : 0 < a.bytecodeCount.size
    · have hx : p.toNat + 4 * cap ≤ 2 ^ 64 :=
        (h.rtPre.2.2.1.2.2 _ (h.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_right _ (hin h0)))).2.1
      have := c3.1
      unfold NoWrap
      omega
    · have := p.isLt
      unfold NoWrap
      omega

end

end

#guard_axioms I5.move
#guard_axioms C5.done
#guard_axioms bc_words

end ProverAsm.Layout.X64.Build.Back
