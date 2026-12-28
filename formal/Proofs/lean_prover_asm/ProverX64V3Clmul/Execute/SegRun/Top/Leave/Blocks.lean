module

public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Head
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Step
public import ProverX64V3Clmul.Execute.SegRun.Top.LinesOff
public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Objs
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Hints.Contract

/-!
# `segments::run`'s tail (x86-64): its blocks

`tailDs`: the blocks the tail frees whatever the dispatch's outcome, in order; `blocks_split`: the
function's live blocks at 4693 are those, `frame1`'s buffer and the objects' blocks at the end, no block
twice; `tail_site`: `TSite` at 4693.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun (outBytes)
open ProverX64V3Clmul.KeccakGkr (apart_of_pairwise)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (tab_obj ma_obj)
@[expose] public section
/-- **The blocks the tail frees**, in order: the outputs', the placeholder table's, the pages', the
bounds', the prediction's three. -/
def tailDs (h : Hdrs) (g0 : List Region) : List Region :=
  [(h.ob, outBytes * h.cap)] ++ g0 ++ h.hp.block 8 ++ [(h.bp, 8 * h.nb)] ++ h.hc.block 8 ++
    h.hd.block 8 ++ h.ha.block 48
end
public section
variable [Host] {c : Ctx} {σ : RtState} {bl own buf base rest g0 : List Region} {tb : Option GPowHdr}
  {d : DataMem} {h : Hdrs} {t : GPow}
/-- Live blocks, no block twice, are pairwise apart. -/
theorem pairwise_live {lv l : List Region} (hso : Sofar c σ lv tb d) (hl : ∀ x ∈ l, x ∈ σ.live)
    (hn : l.Nodup) : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
  hn.imp_of_mem fun ha hb hne ↦ apart_of_pairwise hso.apart.2.1 (hl _ ha) (hl _ hb) hne
/-- **The function's live blocks at 4693**: the freed, `frame1`'s buffer, the objects' at the end. -/
theorem blocks_split (hso : Sofar c σ (bl ++ own) tb d) (hbl : bl = base ++ (g0 ++ rest))
    (hown : ∀ b, b ∈ own ↔ b ∈ h.vecs ∨ b ∈ h.hg.blocks t ∨ b ∈ buf)
    (hdj : Disjoint (bl ++ (h.vecs ++ (h.hg.blocks t ++ buf)))) :
    (∀ x, x ∈ bl ++ own ↔ x ∈ tailDs h g0 ++ ((base ++ (h.hg.blocks t ++ rest)) ++ buf)) ∧
      (tailDs h g0 ++ ((base ++ (h.hg.blocks t ++ rest)) ++ buf)).Nodup := by
  have hp : (bl ++ (h.vecs ++ (h.hg.blocks t ++ buf))).Perm
      (tailDs h g0 ++ ((base ++ (h.hg.blocks t ++ rest)) ++ buf)) := by
    rw [hbl, List.perm_iff_count]
    intro a
    simp only [tailDs, Hdrs.vecs, List.count_append]
    omega
  have hm : ∀ x, x ∈ bl ++ own ↔ x ∈ bl ++ (h.vecs ++ (h.hg.blocks t ++ buf)) := fun x ↦ by
    simp only [List.mem_append, hown]
  refine ⟨fun x ↦ (hm x).trans hp.mem_iff, hp.nodup_iff.mp (hdj.2.imp_of_mem fun {a b} ha _ hab e ↦ ?_)⟩
  subst e
  have hpos := (hso.apart.2.2 a (hso.live_of_lv ((hm a).mpr ha))).2.2.2.2.1
  unfold Apart at hab
  omega
/-- **`TSite` at 4693**, the tail freeing `tailDs` and maybe `frame1`'s buffer. -/
theorem tail_site (hp : Placed code c.k) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) {me : MachineData}
    (hso : Sofar c σ (bl ++ own) tb me.dmem) (env : RunEnv c σ tb me.dmem) {it : BitVec 64}
    (hsl : HeadSlots c it me.dmem)
    (hm : ∀ x, x ∈ bl ++ own ↔ x ∈ tailDs h g0 ++ ((base ++ (h.hg.blocks t ++ rest)) ++ buf))
    (hn : (tailDs h g0 ++ ((base ++ (h.hg.blocks t ++ rest)) ++ buf)).Nodup) :
    TSite c σ me (bl ++ own) tb (tailDs h g0 ++ buf) (KeptB c (h.hg.blocks t)) ∧
      ∀ x ∈ base ++ (h.hg.blocks t ++ rest), x ∈ σ.live ∧ x ∉ tailDs h g0 ++ buf := by
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
  obtain ⟨n4, n5, n6⟩ := List.nodup_append.mp n2
  have hB : ∀ x ∈ base ++ (h.hg.blocks t ++ rest), x ∈ σ.live ∧ x ∉ tailDs h g0 ++ buf := fun x hx ↦
    ⟨hso.live_of_lv ((hm x).mpr (List.mem_append_right _ (List.mem_append_left _ hx))), fun h' ↦
      (List.mem_append.mp h').elim (fun h' ↦ n3 x h' x (List.mem_append_left _ hx) rfl)
        fun h' ↦ n6 x hx x h' rfl⟩
  refine ⟨⟨hp, hL, hfree, hso, env, hsl.res, hsl.g, fun x hx ↦ (hm x).mpr ?_, ?_, fun p hp ↦ ?_⟩, hB⟩
  · exact (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦
      List.mem_append_right _ (List.mem_append_right _ h)
  · exact List.nodup_append.mpr ⟨n1, n5, fun a ha b hb ↦ n3 a ha b (List.mem_append_right _ hb)⟩
  · rcases hp with hp | hp | ⟨b, hb, hin⟩
    · exact .inl ⟨(c.res, 104), List.mem_cons_self, hp⟩
    · exact .inl ⟨_, ma_obj c, tab_obj hp⟩
    · have := hB b (List.mem_append_right _ (List.mem_append_left _ hb))
      exact .inr ⟨b, this.1, this.2, hin⟩
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
