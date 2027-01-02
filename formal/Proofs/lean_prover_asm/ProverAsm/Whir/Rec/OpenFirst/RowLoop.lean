module

public import ProverAsm.Whir.Rec.OpenFirst.RowTurn
public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Step
public import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Heavy

/-!
# The openings of level 0: the loop over the opened leaves (x86-64)

- `news`: the blocks that the turns so far have allocated. `RowToks`: the list of the rows so far, each with its lanes in a block of its own.
- `row_turn`: a turn of the loop, from 3817 to 3817 or to 3977. `row_loop`: all turns.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

@[expose] public section

/-- The blocks of `c` bytes that `i` turns allocated, the last one first. -/
def news (c : Nat) (bs : Nat → BitVec 64) : Nat → List (BitVec 64 × Nat)
  | 0 => []
  | i + 1 => (bs i, c) :: news c bs i

/-- **The list of the rows** at `tp`: `i` of them, row `t` with the `n` numbers from `z t` on in the block `bs t`. -/
def RowToks (n : Nat) (G z : Nat → Nat) (tp : BitVec 64) (bs : Nat → BitVec 64) (i : Nat) (m : MachineData) : Prop :=
  ∀ t < i, (WordAt m.dmem (tp + BitVec.ofNat 64 (24 * t)) 8 (8 * n) ∧ WordAt m.dmem (tp + BitVec.ofNat 64 (24 * t + 8)) 8 (bs t).toNat ∧ WordAt m.dmem (tp + BitVec.ofNat 64 (24 * t + 16)) 8 (8 * n)) ∧
    Has n (fun j ↦ G (z t + j)) (bs t) m

end

public section

theorem mem_news {c : Nat} {bs : Nat → BitVec 64} {x : BitVec 64 × Nat} : ∀ {i : Nat}, x ∈ news c bs i ↔ ∃ t < i, x = (bs t, c)
  | 0 => by simp [news]
  | i + 1 => by
    rw [news, List.mem_cons, mem_news]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact ⟨i, by omega, h⟩
      · exact ⟨t, by omega, h⟩
    · rintro ⟨t, ht, h⟩
      by_cases e : t = i
      · exact .inl (e ▸ h)
      · exact .inr ⟨t, by omega, h⟩

theorem news_congr {c : Nat} {bs bs' : Nat → BitVec 64} : ∀ {i : Nat}, (∀ t < i, bs' t = bs t) → news c bs' i = news c bs i
  | 0, _ => rfl
  | i + 1, h => by rw [news, news, h i (by omega), news_congr fun t ht ↦ h t (by omega)]

/-- The list in a later state that leaves its bytes. -/
theorem RowToks.keep {n : Nat} {G z : Nat → Nat} {tp : BitVec 64} {bs bs' : Nat → BitVec 64} {i : Nat} {m m' : MachineData} (h : RowToks n G z tp bs i m) (hb : ∀ t < i, bs' t = bs t)
    (h1 : ∀ x < 24 * i, m'.dmem.get? (tp + BitVec.ofNat 64 x) = m.dmem.get? (tp + BitVec.ofNat 64 x)) (h2 : ∀ t < i, ∀ q, InRange (bs t) (8 * n) q → m'.dmem.get? q = m.dmem.get? q) : RowToks n G z tp bs' i m' := fun t ht ↦ by
  obtain ⟨⟨w1, w2, w3⟩, w4⟩ := h t ht
  have e : ∀ {o v : Nat}, o + 8 ≤ 24 * i → WordAt m.dmem (tp + BitVec.ofNat 64 o) 8 v → WordAt m'.dmem (tp + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ hw.of_agree fun j hj ↦ by
    rw [HeapWalk.shift_add]
    exact h1 _ (by omega)
  rw [hb t ht]
  exact ⟨⟨e (by omega) w1, e (by omega) w2, e (by omega) w3⟩, w4.same fun j hj ↦ h2 t ht _ (inRange_lt hj)⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {sp gp rp tp : BitVec 64} {cS cX cG : Nat} {Q X G idx : Nat → Nat}
  {l n w N tag i : Nat} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hp : Placed recCode k)
  (halloc : RustAllocSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S) (stop : ∀ st', StageStop (recStage k) s0 st' → Z st')
include H hAr hp halloc hSr0 stop

local notation "Go" => Eventually (step1 Host.exe)

/-- **The loop's head** in turn `i`, in the state `st`: `own` are the held blocks without the rows' so far, `bs` the rows'. -/
structure _root_.ProverAsm.Whir.Rec.OpenFirst.LoopAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own R : List (BitVec 64 × Nat)) (sp gp rp tp : BitVec 64) (cS cX cG : Nat) (Q X G idx : Nat → Nat) (l n w N tag i : Nat) (mS : MachineData) (bs : Nat → BitVec 64) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines (news (8 * n) bs i ++ own) m
  cx : RowCx ps m0 (news (8 * n) bs i ++ own) (news (8 * n) bs i ++ R) sp gp rp tp cS cX cG Q X G idx l n w N tag m
  toks : RowToks n G (laneStart w n idx) tp bs i m
  frame : FrSame m0 recFrame (recFrame + 8 + 8) [(0, 8)] mS.dmem m.dmem
  same : OwnSame ((ps, proverStateBytes) :: R) mS.dmem m.dmem
  r14 : reg m .r14 = reg mS .r14

local notation "Loop'" => LoopAt rt S σ T pool wp tb cell sc blocks ps m0

/-- **A turn of the loop.** -/
theorem row_turn {mS : MachineData} {bs : Nat → BitVec 64} (hT : (tp, 24 * N) ∈ own) (hN : i < N) (h : Loop' σ' lines own R sp gp rp tp cS cX cG Q X G idx l n w N tag i mS bs st.data)
    (hpc : st.pc = Host.addrOf (k + 3817)) (h10 : reg st.data .r10 = BitVec.ofNat 64 N) (h11 : reg st.data .r11 = tp) (h13 : reg st.data .r13 = BitVec.ofNat 64 i) (hbp : reg st.data .rbp = sp)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 l) (hdi : reg st.data .rdi = gp) (hr : Reaches s0 st)
    (cont : ∀ st' σ2 bs', Loop' σ2 lines own R sp gp rp tp cS cX cG Q X G idx l n w N tag (i + 1) mS bs' st'.data → reg st'.data .r10 = BitVec.ofNat 64 N → reg st'.data .rbp = sp → Reaches s0 st' →
      (i + 1 < N ∧ st'.pc = Host.addrOf (k + 3817) ∧ reg st'.data .r11 = tp ∧ reg st'.data .r13 = BitVec.ofNat 64 (i + 1) ∧ reg st'.data .rbx = BitVec.ofNat 64 l ∧ reg st'.data .rdi = gp ∨
        i + 1 = N ∧ st'.pc = Host.addrOf (k + 3977) ∧ FrWord m0 72 (reg st'.data .rbx).toNat st'.data ∧ reg st'.data .r8 = BitVec.ofNat 64 N) → Go Z st') : Go Z st := by
  have hS : recFrame + 8 ≤ S := by omega
  have C := h.cx
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  have hT' : (tp, 24 * N) ∈ news (8 * n) bs i ++ own := List.mem_append_right _ hT
  refine row_find H hAr hS hp C (i := i) hN hpc ⟨Mid.start h.kept, h10, h11, h13, hbp, hbx, hdi⟩ hr fun st1 hpc1 h1 hax1 h121 hr1 ↦ ?_
  refine row_block H hAr hS hp C halloc hSr0 hN hpc1 h1 hax1 h121 hr1 stop fun st2 σ2 b hpc2 hk2 hno hf2 hs2 hb2 ax2 r102 r112 r132 rbp2 rbx2 rdx2 rdi2 r142 hr2 ↦ ?_
  have f : ∀ {o v : Nat}, FrWord m0 o v st.data → clear [(0, 8)] o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st2.data := fun hw hc ho ↦ hf2.frWord hw hc ho
  have w680 := f (o := 680) (C.words (680, 8 * n) (List.mem_of_getElem? (i := 12) rfl)) (by decide) (by decide)
  have w96 := f (o := 96) (C.words (96, N) (List.mem_of_getElem? (i := 3) rfl)) (by decide) (by decide)
  have hnT : ∀ x ∈ news (8 * n) bs i ++ R, x ≠ (tp, 24 * N) := fun x hx e ↦ C.bT.2 (List.mem_cons_of_mem _ (e ▸ hx))
  let bs' : Nat → BitVec 64 := fun t ↦ if t = i then b else bs t
  have e0 : ∀ t < i, bs' t = bs t := fun t ht ↦ ite_eq_right (by omega)
  have ei : bs' i = b := ite_eq_left rfl
  have en : news (8 * n) bs' (i + 1) = (b, 8 * n) :: news (8 * n) bs i := by rw [news, ei, news_congr e0]
  refine row_put H hAr hS hp (F := (b, 8 * n) :: (news (8 * n) bs i ++ R)) hk2 (List.mem_cons_of_mem _ hT') (fun x hx ↦ ?_) hN z5 w680 w96 (by omega) hpc2 ax2 r102 r112 r132 rbp2 rbx2 rdx2 rdi2 hr2
    fun st3 hk3 hf3 hs3 ht3 hw3 r103 rbp3 r143 hr3 hx3 ↦ ?_
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.mem_cons_self, fun e ↦ hno (e ▸ hT')⟩
    · exact ⟨List.mem_cons_of_mem _ (C.hR x hx), hnT x hx⟩
  have hsub : ∀ x ∈ (ps, proverStateBytes) :: (news (8 * n) bs i ++ R), x ∈ (ps, proverStateBytes) :: (news (8 * n) bs i ++ own) := fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (C.hR x hx)
  have hsub' : ∀ x ∈ (ps, proverStateBytes) :: (news (8 * n) bs i ++ R), x ∈ (ps, proverStateBytes) :: (b, 8 * n) :: (news (8 * n) bs i ++ R) := fun x hx ↦
    (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have S3 : OwnSame ((ps, proverStateBytes) :: (news (8 * n) bs i ++ R)) st.data.dmem st3.data.dmem := (hs2.sub hsub).trans (hs3.sub hsub')
  have F3 : FrSame m0 recFrame (recFrame + 8 + 8) [(0, 8)] st.data.dmem st3.data.dmem := (hf2.trans hf3).mono (by decide)
  have hmem : ∀ t < i, (bs t, 8 * n) ∈ news (8 * n) bs i := fun t ht ↦ mem_news.mpr ⟨t, ht, rfl⟩
  refine cont st3 σ2 bs' ⟨?_, ?_, fun t ht ↦ ?_, (h.frame.trans F3).mono (by decide), h.same.trans (S3.sub fun x hx ↦ ?_), r143.trans (r142.trans h.r14)⟩ r103 rbp3 hr3 hx3
  · rw [en]
    exact hk3
  · rw [en]
    refine C.keep F3 (by decide) S3 (fun x hx ↦ List.mem_cons_of_mem _ hx) (fun x hx ↦ ?_) ⟨List.mem_cons_of_mem _ hT', fun hx ↦ ?_⟩
    · exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (C.hR x hx)
    · rcases List.mem_cons.mp hx with e | hx
      · exact C.bT.2 (e ▸ List.mem_cons_self)
      · rcases List.mem_cons.mp hx with e | hx
        · exact hno (e ▸ hT')
        · exact hnT _ hx rfl
  · by_cases e : t = i
    · subst e
      rw [ei]
      exact ⟨hw3, hb2.same fun j hj ↦ hs3 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (inRange_lt hj)⟩
    · refine h.toks.keep e0 (fun x hx ↦ ?_) (fun t' ht' q hq ↦ S3 _ (List.mem_cons_of_mem _ (List.mem_append_left _ (hmem t' ht'))) q hq) t (by omega)
      exact (ht3 x (by omega) (.inl hx)).trans (hs2 _ (List.mem_cons_of_mem _ hT') _ (inRange_lt (by show x < 24 * N; omega)))
  · exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)

/-- **All turns of the loop.** -/
theorem row_loop {mS : MachineData} (hT : (tp, 24 * N) ∈ own)
    (cont : ∀ st' σ2 bs, st'.pc = Host.addrOf (k + 3977) → Loop' σ2 lines own R sp gp rp tp cS cX cG Q X G idx l n w N tag N mS bs st'.data → reg st'.data .r10 = BitVec.ofNat 64 N → reg st'.data .rbp = sp →
      FrWord m0 72 (reg st'.data .rbx).toNat st'.data → reg st'.data .r8 = BitVec.ofNat 64 N → Reaches s0 st' → Go Z st') :
    ∀ (c i : Nat), i + c = N → 0 < c → ∀ (σ' : RtState) (bs : Nat → BitVec 64) (st : MachineState), Loop' σ' lines own R sp gp rp tp cS cX cG Q X G idx l n w N tag i mS bs st.data → st.pc = Host.addrOf (k + 3817) →
      reg st.data .r10 = BitVec.ofNat 64 N → reg st.data .r11 = tp → reg st.data .r13 = BitVec.ofNat 64 i → reg st.data .rbp = sp → reg st.data .rbx = BitVec.ofNat 64 l → reg st.data .rdi = gp → Reaches s0 st → Go Z st
  | 0, _, _, h0 => absurd h0 (Nat.lt_irrefl 0)
  | c + 1, i, hc, _ => fun σ' bs st h hpc h10 h11 h13 hbp hbx hdi hr ↦
    row_turn H hAr hp halloc hSr0 stop hT (by omega) h hpc h10 h11 h13 hbp hbx hdi hr fun st' σ2 bs' h' r10 rbp hr' hx ↦ by
      rcases hx with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
      · exact row_loop hT cont c (i + 1) (by omega) (by omega) σ2 bs' st' h' h2 r10 h3 h4 rbp h5 h6 hr'
      · rw [h1] at h'
        exact cont st' σ2 bs' h2 h' r10 rbp h3 h4 hr'

end

end

end ProverAsm.Whir.Rec.OpenFirst
