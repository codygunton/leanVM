module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopProbe
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Model

/-!
# `Mem::spread` (x86-64): the pop's miss

`miss_step`: the popped cell `p` absent from the links' table (`find` finds nothing), it has no
links (`links_nil_of_find`), the `Mem` is the one with `p`'s links emptied, and `wMiss` writes an
empty moved `Vec` (capacity `0`, pointer `4`) into the frame and goes to the free (`215`): a pass
with no cell (`ElemAt` at `[]`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.MemSpread
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

/-- **A cell `find` misses has no links.** -/
theorem links_nil_of_find {d : DataMem} {a ctrl : BitVec 64} {t : LinkT} {links : Nat → List Nat}
    (hl : SegRun.LinksAt d a ctrl t links) {p : Nat} (hf : t.find p = none) : links p = [] := by
  obtain ⟨mp, hr, hget⟩ := hl.rep
  rw [← hget p]
  rcases hmp : mp p with _ | v
  · rfl
  · obtain ⟨i, hi, -⟩ := ProverAsm.Model.Segments.RawTable.find_of_mem hr hmp
    rw [hf] at hi
    cases hi

variable [Host] {c : SCtx} {k : Nat}

/-- **The miss**: from `113`, a pass with no cell at the free. -/
theorem miss_step (hP : c.Pre) (hp : Placed code k) {x : Mem GPow} {p : Nat} {todo : List Nat}
    {st : MachineState} (h : PopMiss c k x p todo st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ElemAt c k (x.setLinks p []) todo (x.links p) st' ∨ AtStop st') st := by
  obtain ⟨hpc, s, th, rfl, H, hf, hr10⟩ := h
  have hnil : s.x.links p = [] := links_nil_of_find H.inv.held.full.mem.links hf
  rw [hnil, show s.x.setLinks p [] = s.x by rw [← hnil]; exact setLinks_self s.x p]
  let env := senv c.F c.ma c.vp st.data [] []
  have hwf : env.WFRo := H.inv.wf0 hP
  have hm : Match env missS st.data :=
    match_body trivial ⟨hr10, trivial⟩ H.regs.1 H.regs.2.1 H.regs.2.2 trivial trivial
  obtain ⟨hb, hk, hmem⟩ := wMiss_S0
  refine walk_then hp wMiss_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hwr : ∀ w ∈ wMiss.S0.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 80 ∧
      ¬ (w.off < 24 ∧ 16 < w.off + w.n) ∧ ¬ (w.off < 64 ∧ 32 < w.off + w.n) := by
    intro w hw
    rw [hmem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  have I1 : SInv c s (th.block 4) st1.data := H.inv.leaf hP hwf rfl rfl hm1
    (fun w hw ↦ .inl ⟨(hwr w hw).1, by have := hwr w hw; omega⟩) (hm1.df.trans H.inv.df)
  let mh : VecHdr := ⟨0#64, 4#64⟩
  have hmb : mh.block 4 = [] := VecHdr.block_of_eq rfl
  have kw : ∀ o, o + 8 ≤ frameBytes → (o + 8 ≤ 8 ∨ (16 ≤ o ∧ o + 8 ≤ 24) ∨
      (32 ≤ o ∧ o + 8 ≤ 64) ∨ 80 ≤ o) → ∀ v, WordAt st.data.dmem (c.F + BitVec.ofNat 64 o) 8 v →
        WordAt st1.data.dmem (c.F + BitVec.ofNat 64 o) 8 v :=
    fun o ho hs v hv ↦ word_kept hm1 (r := 0) rfl ho (fun w hw _ ↦ by have := hwr w hw; omega) hv
  have hoff : ∀ q, InRegions (th.block 4) q → st1.data.dmem.get? q = st.data.dmem.get? q := by
    rintro q ⟨b, hb', hq⟩
    have hO := H.inv.off_held hP (List.mem_append_right _ hb')
    exact leaf_off_frame hm1 hwf rfl (fun w hw ↦ ⟨(hwr w hw).1, by
      have := hwr w hw; unfold frameBytes; omega⟩)
      (not_inRange_of_apart' hO.2.1 (H.inv.base hP).frameNw (apart_symm' hO.2.2.1) hq)
  have fw : ∀ o (n : Nat), (∀ i < 8, findWrite 0 (o + i) wMiss.S0.mem = some (.lit n, i)) →
      o + 8 ≤ frameBytes → n < 2 ^ 64 → WordAt st1.data.dmem (c.F + BitVec.ofNat 64 o) 8 n :=
    fun o n hv ho hn ↦ by
      have := word_written hm1 (r := 0) rfl ho hv
      rwa [show ((Sym.lit n).eval env).toNat = n from by
        show (BitVec.ofNat 64 n).toNat = n
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]] at this
  have hrbp : reg st1.data .rbp = BitVec.ofNat 64 todo.length :=
    (leaf_keep hm1 hk (List.mem_singleton_self _)).trans H.rbp
  refine .done _ (.inl ⟨by simp only [↓reduceIte]; exact hpc1, s, th, mh, [], 0, rfl, rfl,
    ⟨by rw [hmb, List.append_nil]; exact I1, body_leaf hm1 hb, hrbp, kw 56 (by decide) (by omega) _ H.out,
      VFrame.kept hm1 rfl (fun w hw _ ↦ by have := hwr w hw; omega) H.v, ?_,
      Saved0.kept hm1 rfl (fun w hw _ ↦ by have := hwr w hw; omega) H.saved, H.cells,
      fw 8 0 (fun i hi ↦ by rw [hmem]; interval_cases i <;> rfl) (by decide) (by decide),
      fw 24 4 (fun i hi ↦ by rw [hmem]; interval_cases i <;> rfl) (by decide) (by decide),
      ⟨Nat.zero_le _, by decide⟩, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      fun h ↦ absurd h (Nat.lt_irrefl _), fun h ↦ absurd h (Nat.lt_irrefl _), le_rfl⟩⟩)
  obtain ⟨⟨⟨hcapw, hptrw⟩, hl, hc, hw⟩, h16⟩ := H.stack
  have e : c.F + 32#64 + 8#64 = c.F + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
  rw [e] at hptrw
  refine ⟨⟨⟨kw 32 (by decide) (by omega) _ hcapw, ?_⟩, hl, hc, fun i hi ↦
    vec_word hi hl hoff (hw i hi)⟩, kw 16 (by decide) (by omega) _ h16⟩
  rw [e]
  exact kw 40 (by decide) (by omega) _ hptrw

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
