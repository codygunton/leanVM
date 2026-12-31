module

public import ProverX64V3Clmul.Execute.ExecOnce.EntriesCall
public import ProverX64V3Clmul.Execute.ExecOnce.EntryTight
public import ProverX64V3Clmul.Execute.ExecOnce.PlanFold
public import ProverX64V3Clmul.Execute.ExecOnce.TightKit
import ProverX64V3Clmul.Execute.ExecOnce.TightCount
import ProverX64V3Clmul.Execute.SegRun.Frame
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# Few shared reads are enough at `segments::run`'s call (x86-64)

`tightAt_call`: `TightAt` at the call, for the bytes of the plan, of the streams' names and of the witness's entries (`TightReads`), whose number the entry bounds (`EntryTight`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverAsm.Model.Execute
open ProverAsm.Model.End (ReadsIn)
open ProverX64V3Clmul.Execute.WalkMem
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM.Parameters (E)

public section

/-- The regions `f` gives for each element of a list, by its number from `k`. -/
private def regs {α : Type} (f : Nat → α → List Region) : List α → Nat → List Region
  | [], _ => []
  | a :: l, k => f k a ++ regs f l (k + 1)

private theorem mem_regs {α : Type} {f : Nat → α → List Region} {b : Region} : ∀ {l : List α} {k i : Nat} (hi : i < l.length), b ∈ f (k + i) l[i] → b ∈ regs f l k
  | a :: l, k, 0, _, h => List.mem_append_left _ h
  | a :: l, k, i + 1, hi, h => List.mem_append_right _ (mem_regs (i := i) (Nat.lt_of_succ_lt_succ hi) (by rw [show k + 1 + i = k + (i + 1) by omega]; exact h))

private theorem of_regs {α : Type} {f : Nat → α → List Region} {b : Region} : ∀ {l : List α} {k : Nat}, b ∈ regs f l k → ∃ i, ∃ hi : i < l.length, b ∈ f (k + i) l[i]
  | a :: l, k, h => by
    rcases List.mem_append.mp h with h | h
    · exact ⟨0, Nat.succ_pos _, h⟩
    · obtain ⟨i, hi, h⟩ := of_regs h
      exact ⟨i + 1, Nat.succ_lt_succ hi, by rw [show k + (i + 1) = k + 1 + i by omega]; exact h⟩

private theorem sum_regs {α : Type} {f : Nat → α → List Region} {g : α → Nat} (h : ∀ k a, ((f k a).map (·.2)).sum = g a) :
    ∀ (l : List α) (k : Nat), ((regs f l k).map (·.2)).sum = (l.map g).sum
  | [], _ => rfl
  | a :: l, k => by simp only [regs, List.map_append, List.sum_append, h, sum_regs h l, List.map_cons, List.sum_cons]

private theorem sum_mul {α : Type} (g : α → Nat) (n : Nat) : ∀ l : List α, (l.map fun a ↦ n * g a).sum = n * (l.map g).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_mul g n l, Nat.mul_add]

private theorem sum_add {α : Type} (f g : α → Nat) : ∀ l : List α, (l.map fun a ↦ f a + g a).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_add f g l]; omega

/-- A column's values, for the column's header at `a`. -/
private def colReg (d : DataMem) (a : BitVec 64) (col : List E) : Region := (BitVec.ofNat 64 (wordOf d (a + 8#64) 8), 24 * col.length)

/-- The witness's entries: each stream's headers, at `(we t).1`, and its columns. -/
private def entRegs (d : DataMem) (we : Nat → BitVec 64 × Nat) (wit : List (String × List (List E))) : List Region :=
  regs (fun t w ↦ ((we t).1, 24 * w.2.length) :: regs (fun j col ↦ [colReg d ((we t).1 + BitVec.ofNat 64 (24 * j)) col]) w.2 0) wit 0

private theorem entRegs_sum (d : DataMem) (we : Nat → BitVec 64 × Nat) (wit : List (String × List (List E))) :
    ((entRegs d we wit).map (·.2)).sum = 24 * (wit.map (·.2.length)).sum + 24 * (wit.map fun w ↦ (w.2.map List.length).sum).sum := by
  unfold entRegs
  rw [sum_regs (g := fun w ↦ 24 * w.2.length + 24 * (w.2.map List.length).sum), sum_add, sum_mul, sum_mul]
  intro t w
  rw [List.map_cons, List.sum_cons, sum_regs (g := fun col ↦ 24 * List.length col) (fun _ _ ↦ by simp [colReg]), sum_mul]

private theorem entRegs_hdr {d : DataMem} {we : Nat → BitVec 64 × Nat} {wit : List (String × List (List E))} {t j : Nat} (ht : t < wit.length) (hj : j < wit[t].2.length)
    {q : Nat} (hq : q < 24) : InRegions (entRegs d we wit) ((we t).1 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 q) := by
  refine ⟨((we t).1, 24 * wit[t].2.length), mem_regs ht (by rw [Nat.zero_add]; exact List.mem_cons_self), ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add (by dsimp only; omega)

private theorem entRegs_col {d : DataMem} {we : Nat → BitVec 64 × Nat} {wit : List (String × List (List E))} {t j : Nat} (ht : t < wit.length) (hj : j < wit[t].2.length)
    {q : BitVec 64} (hq : InRange (colReg d ((we t).1 + BitVec.ofNat 64 (24 * j)) wit[t].2[j]).1 (24 * wit[t].2[j].length) q) : InRegions (entRegs d we wit) q := by
  refine ⟨_, mem_regs ht (List.mem_cons_of_mem _ (mem_regs hj (List.mem_singleton_self _))), ?_⟩
  simp only [Nat.zero_add]
  exact hq

variable {c : Call} {x : PCx} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat} {d : MachineData} {wb : List Region} {R : BitVec 64 → Prop} {cp : Compiled}
  {ids : List Nat} {mk : Nat → Option Nat} {at' : List Nat} {ph : PlanHdr} {plan : Plan} {pr : LeanIsaProgram}

/-- **Few of the shared reads `R` are enough at the call.** `hT`: what the entry bounds; `src`, `hL`: the plan's bytes; `hP`, `hstr`, `hvs`: the streams, their names and their
`Vec`; `hE`, `hsw`: the witness's columns, in the blocks `wb`; `hRp`, `hRw`: `R` has the program's bytes and these blocks'. -/
theorem tightAt_call [WalkMem.SitesLaw] (hT : EntryTight c cp x.wit) (src : PlanSrc R d.dmem (reg d .rsi) cp ids mk at' ph) (hprog : ph.program = c.prog)
    (hL : PlanLists cp ids mk at' ph.lfirst plan) (hids : ids.length ≤ 2 ^ 32) (h0 : 0 < cp.prog.size) (hm : cp.prog.size + 2 < ProverAsm.Model.Hints.maxIndex)
    (hs0 : ∀ q, SegWalk.sitesFoot c.m0.dmem c.prog q → d.dmem.get? q = c.m0.dmem.get? q) (h728 : WordAt d.dmem (reg d .rdx + 728#64) 8 ph.program.toNat)
    (hP : PSt c x x.T H ss ps hsv) (hw : WitOf c x.wit x.we) (hmo : modelAt x x.T = planFold cp x.wit) (hstr : StrsAt c d.dmem H.s.ptr ss)
    (hvs : WordAt d.dmem (reg d .rcx + 8#64) 8 H.s.ptr.toNat) (hE : WitSrc wb c.m0.dmem x.wit x.we)
    (hsw : ∀ q, InRegions wb q → d.dmem.get? q = c.m0.dmem.get? q) (hRp : ∀ q, ProgIn c q → R q) (hRw : ∀ q, InRegions wb q → R q) :
    TightAt R plan pr (planNew cp x.wit).1.streams d := by
  obtain ⟨qf, hq⟩ : ∃ qf : Nat → BitVec 64, ∀ i (hi : i < ss.length), StrRefP d.dmem (H.s.ptr + BitVec.ofNat 64 (40 * i)) (qf i) ss[i].1 ∧ NameOk c (qf i) ss[i].1 :=
    ⟨fun i ↦ if hi : i < ss.length then (hstr i hi).1.choose else 0, fun i hi ↦ by
      simp only [hi, ↓reduceDIte]
      exact (hstr i hi).1.choose_spec⟩
  let nr := regs (fun i (e : StrE) ↦ [(qf i, e.1.utf8ByteSize)]) ss 0
  let er := entRegs c.m0.dmem x.we x.wit
  have hb : SitesLaw.At d.dmem ph.program := hprog ▸ SitesLaw.of_foot hT.bare hs0
  have hss : ss.map (·.1) = (planFold cp x.wit).1 := by
    obtain ⟨_, _, e⟩ := hP.mod
    rw [← hmo, ← e]
  have hns : (nr.map (·.2)).sum ≤ 2 ^ 32 := by
    show ((regs _ ss 0).map (·.2)).sum ≤ _
    rw [sum_regs (g := fun e : StrE ↦ e.1.utf8ByteSize) (fun _ _ ↦ by simp)]
    have h1 : ((planFold cp x.wit).1.map (·.utf8ByteSize)).sum ≤ 2 ^ 32 := hT.names
    rw [← hss, List.map_map] at h1
    exact h1
  have hes : (er.map (·.2)).sum ≤ 2 ^ 38 := by
    show ((entRegs _ _ _).map (·.2)).sum ≤ _
    rw [entRegs_sum]
    have := hT.entries
    have := hT.values
    omega
  let T := TightReads d.dmem (reg d .rsi) cp ids ph nr er
  have hTn : ∀ q, InRegions nr q → T q := fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  have hTe : ∀ q, InRegions er q → T q := fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))
  have hTR : ∀ q, T q → R q := by
    have rng : ∀ {a : BitVec 64} {n : Nat} {q : BitVec 64}, ReadsIn R a n → InRange a n q → R q := fun hr hq ↦ by
      obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hq
      exact hr i hi
    rintro q (h | h | h | ⟨j, hj, i, hi, h | h⟩ | h | h | h | h | ⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact rng src.hdr.2 h
    · exact rng src.atsR.2 h
    · exact rng src.listsR.2 h
    · exact rng (src.reads.hint j hj i hi).1 h
    · exact (src.reads.hint j hj i hi).2 _ h
    · exact rng src.idsR.2 h
    · exact rng src.progR.2 h
    · exact rng src.opsR.2 h
    · exact src.sitesR q h
    · obtain ⟨i, hi, hb⟩ := of_regs hb
      obtain rfl := List.mem_singleton.mp hb
      rw [Nat.zero_add] at h
      obtain ⟨j, hj, rfl⟩ := SegRun.inRange_addr h
      exact hRp _ ((hq i hi).2.2.2.2 j hj)
    · obtain ⟨t, ht, hb⟩ := of_regs hb
      rw [Nat.zero_add] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr h
        have hi : i < 24 * x.wit[t].2.length := hi
        have h1 := (hE t ht (i / 24) (by omega)).2.choose_spec.2.1 (i % 24) (Nat.mod_lt _ (by decide))
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at h1
        exact hRw _ h1
      · obtain ⟨j, hj, hb⟩ := of_regs hb
        rw [Nat.zero_add] at hb
        obtain rfl := List.mem_singleton.mp hb
        obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr h
        obtain ⟨-, v, v1, -, -, v4, -⟩ := hE t ht j hj
        have e : (colReg c.m0.dmem ((x.we t).1 + BitVec.ofNat 64 (24 * j)) x.wit[t].2[j]).1 = v.ptr := by
          show BitVec.ofNat 64 (wordOf _ _ 8) = _
          rw [v1.2.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [e]
        exact hRw _ (v4 i hi)
  have hrd : PlanReads T d.dmem (reg d .rsi) cp ids ph :=
    { hdr := fun _ hi ↦ .inl (inRange_add hi)
      ats := fun _ hi ↦ .inr (.inl (inRange_add hi))
      lists := fun _ hi ↦ .inr (.inr (.inl (inRange_add hi)))
      hint := fun j hj i hi ↦ ⟨fun _ hk ↦ .inr (.inr (.inr (.inl ⟨j, hj, i, hi, .inl (inRange_add hk)⟩))), fun _ hp ↦ .inr (.inr (.inr (.inl ⟨j, hj, i, hi, .inr hp⟩)))⟩
      ids := fun _ hi ↦ .inr (.inr (.inr (.inr (.inl (inRange_add hi)))))
      prog := fun _ hi ↦ .inr (.inr (.inr (.inr (.inr (.inl (inRange_add hi))))))
      ops := fun _ hi ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_add hi)))))))
      sites := fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))}
  refine ⟨T, tight_noLong src (SitesLaw.short hb) hT.size hT.lists hT.hints hT.arms hids hns hes, hTR,
    ⟨ph, ⟨fun d' hag ↦ src.shared_at hrd hL h0 (Nat.lt_trans hT.size (by decide)) hm hag, hb⟩, h728⟩, fun {x0 es bl} hx hO ↦ ?_⟩
  obtain ⟨hm, hs', ent, hc, pcs, rh, hk, h1, h2, h3, h4⟩ := hO
  have ep : hs'.ptr = H.s.ptr := BitVec.eq_of_toNat_eq (h2.streams.2.1.2.symm.trans hvs.2)
  have el : x0.2.1.streams.toList = (modelAt x x.T).2.1 := by
    rw [hx, hmo]
    rfl
  have hcol : ∀ d' : DataMem, (∀ q, T q → d'.get? q = d.dmem.get? q) → ∀ t (ht : t < x.wit.length), ∀ j (hj : j < x.wit[t].2.length),
      SegWalk.EntryVecAt T d' ((x.we t).1 + BitVec.ofNat 64 (24 * j)) x.wit[t].2[j] := fun d' hag t ht j hj ↦ by
    obtain ⟨n1, v, v1, v2, v3, v4, v5⟩ := hE t ht j hj
    have e : (colReg c.m0.dmem ((x.we t).1 + BitVec.ofNat 64 (24 * j)) x.wit[t].2[j]).1 = v.ptr := by
      show BitVec.ofNat 64 (wordOf _ _ 8) = _
      rw [v1.2.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact column_at (R' := fun q ↦ T q ∧ InRegions wb q) n1 ⟨v, v1, fun q hq ↦ ⟨hTe _ (entRegs_hdr ht hj hq), v2 q hq⟩, v3,
      fun q hq ↦ ⟨hTe _ (entRegs_col ht hj (by rw [e]; exact inRange_add hq)), v4 q hq⟩, v5⟩ (fun _ h ↦ h.1) fun q hq ↦ (hag q hq.1).trans (hsw q hq.2)
  refine ⟨hm, hs', ent, hc, pcs, rh, hk, h1, h2, fun i hi ↦ ?_, h4⟩
  have hi' : i < (modelAt x x.T).2.1.length := by rw [← el]; exact hi
  have hs : i < ss.length := by
    have h5 := hi'
    rwa [modelAt_streams, List.length_map, hmo, ← hss, List.length_map] at h5
  have ee : x0.2.1.streams[i] = (modelAt x x.T).2.1[i] := by simp only [← el, Array.getElem_toList]
  refine ⟨fun d' hag xs hxs j hj ↦ ?_, ?_⟩
  · have h5 := entries_of (R := T) (K := rowsHeld) hw hP hstr hcol i hi' d' hag xs (ee ▸ hxs) j hj
    have h6 : (ent i).1 = (entAt d.dmem H.s.ptr i).1 := by
      show _ = BitVec.ofNat 64 (wordOf _ _ 8)
      have h7 := (h2.stream i hi).entries.2
      rw [ep, BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add] at h7
      rw [h7, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [h6]
    exact h5
  · obtain ⟨⟨w0, w8, -⟩, hok⟩ := hq i hs
    rw [ep]
    refine ⟨(qf i).toNat, _, w0, w8, hok.2.1, ?_, fun j hj ↦ hTn _ ⟨(qf i, ss[i].1.utf8ByteSize), mem_regs hs (by rw [Nat.zero_add]; exact List.mem_singleton_self _), ?_⟩⟩
    · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hok.1
    · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact inRange_add hj

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.tightAt_call
