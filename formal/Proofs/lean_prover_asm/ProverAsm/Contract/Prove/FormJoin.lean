module

public import ProverAsm.Contract.Prove.FormStep
public import ProverAsm.Runtime.DispatchRt

/-!
# `Leaves` of two calls in a row

`Leaves.trans`: a walk's `Leaves` up to a call, and the callee's, are the walk's `Leaves` after it. The callee is given
all the blocks handed out so far, or there are none (`cpu::prove`: `execute_with` hands out the run's and the lanes'
blocks, and `prove_execution` is given them).
-/

namespace ProverAsm.Contract.Prove.Form

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem TableStep tableNew)

public section

variable [Kraken.Labels] {V : EnvVocab} {rt : Runtime} {S Sc : Nat} {σ σ1 σ2 : RtState} {E E1 E2 : V.Env}
  {dt dt1 dt2 : Option GPowHdr} {W W1 : BitVec 64 → Prop} {Gv bl bl1 : List HeapBlock} {m m1 m2 m' : MachineData}

omit [Kraken.Labels] in
/-- A block live at the entry that the call may not free has no byte that it may take or hand out. `hlive`: the blocks
it may free are live, if not empty. -/
theorem not_source_of_live (hla : LiveApart σ m.dmem) (hlive : ∀ b, Freed V E Gv b → 0 < b.2 → b ∈ σ.live)
    {b : HeapBlock} (hb : b ∈ σ.live) (hn : ¬ Freed V E Gv b) {i : Nat} (hi : i < b.2) :
    ¬ Source σ m (Freed V E Gv) (b.1 + BitVec.ofNat 64 i) := by
  rintro (h | h | ⟨c, hc, hp⟩)
  · exact hla.1 b hb i hi h
  · have hm := (hla.2.2 b hb).1 i hi
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  · have hpos : 0 < c.2 := Nat.zero_lt_of_lt hp
    exact live_not_both hla hb (hlive c hc hpos) (fun e ↦ hn (e ▸ hc)) (ProverAsm.Runtime.inRange_add hi) hp

/-- **`Leaves` of two calls in a row**, the second from `m1` with `Sc` bytes of stack on the function's, writing `W1`,
given the blocks `Gv1`, among those that the first ones handed out; `n1` holds the memory at the second's call (its
registers are the entry's, as `Leaves` asks), `m'` the memory at its return. -/
theorem Leaves.trans {Gv1 : List HeapBlock} {n1 : MachineData} (hV : V.Laws)
    (h0 : Leaves V rt S σ σ1 E E1 dt dt1 W Gv bl m n1) (hn1 : m1.dmem = n1.dmem)
    (h1 : Leaves V rt Sc σ1 σ2 E1 E2 dt1 dt2 W1 Gv1 bl1 m1 m2) (hla : LiveApart σ m.dmem)
    (hlive : ∀ b, Freed V E Gv b → 0 < b.2 → b ∈ σ.live) (hg : ∀ b ∈ Gv1, b ∈ bl)
    (hW : ∀ p, W1 p → W p ∨ scratch m S p) (hsc : ∀ p, scratch m1 Sc p → scratch m S p)
    (htop : ∀ T, TopologyAt T m.dmem → TopologyAt T m1.dmem) (hd : m'.dmem = m2.dmem)
    (hs : SavedOff (fun p ↦ σ.own p ∨ ∃ b, Freed V E Gv b ∧ InRange b.1 b.2 p) m m')
    (hdf : m'.df = false) : Leaves V rt S σ σ2 E E2 dt dt2 W Gv bl1 m m' := by
  obtain ⟨-, -, -, hsame, -, -⟩ := h0.post
  have hhole : ∀ p, InHole p → (m.dmem.get? p).isNone → (m1.dmem.get? p).isNone := by rw [hn1]; exact h0.hole
  have hby : ∀ p, V.Bytes E1 m1.dmem p → ¬ σ1.own p ∧ ¬ InRegions bl p ∧
      (V.Bytes E m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions Gv p) := by rw [hn1]; exact h0.bytes
  have hwr : ∀ p, V.Writes E1 m1.dmem p → V.Writes E m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨
      InRegions Gv p := by rw [hn1]; exact h0.writes
  -- a mapped byte stays mapped, or the first call may have taken it
  have hk : ∀ p, (m.dmem.get? p).isSome → (m1.dmem.get? p).isSome ∨ Source σ m (Freed V E Gv) p := fun p hp ↦ by
    by_cases hx : σ.own p ∨ ∃ b, Freed V E Gv b ∧ InRange b.1 b.2 p
    · exact .inr (hx.imp_right .inr)
    · rw [hn1]
      exact .inl (h0.post.1.2 p hx hp)
  rw [← hn1] at hsame
  have src : ∀ p, Source σ1 m1 (Freed V E1 Gv1) p → Source σ m (Freed V E Gv) p := fun p hp ↦
    h0.source_trans (fun p hp ↦ (hk p hp).imp_left fun h ↦ hn1 ▸ h) (fun b hb ↦ .inl (hg b hb)) (by
      unfold Source at hp ⊢
      rwa [← hn1])
  have unm : ∀ p, (m1.dmem.get? p).isNone → Source σ m (Freed V E Gv) p := fun p hp ↦ by
    cases e : m.dmem.get? p with
    | none => exact .inr (.inl (by rw [e]; rfl))
    | some v =>
      refine (hk p (by rw [e]; rfl)).elim (fun h ↦ ?_) id
      rw [Option.isNone_iff_eq_none.mp hp] at h
      cases h
  -- A byte that the calls may take is in the function's footprint.
  have out : ∀ p, Source σ m (Freed V E Gv) p → σ.own p ∨ (m.dmem.get? p).isNone ∨
      V.Writes E m.dmem p ∨ InRegions Gv p := by
    rintro p (hp | hp | ⟨b, hb | hb, hp⟩)
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inr ⟨b, hb, hp⟩))
    · exact .inr (.inr (.inl (hV.lines_writes b hb p hp)))
  have giv : ∀ p, InRegions Gv1 p → Source σ m (Freed V E Gv) p := fun p ⟨b, hb, hp⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := InRange.offset hp
    exact (h0.out.2 b (hg b hb)).2.2 i hi
  have tab : ∀ p, TableMem dt1 p → TableMem dt2 p := by
    rintro p (hp | ⟨g, rfl, hp⟩)
    · exact .inl hp
    · exact .inr ⟨g, h1.step rfl, hp⟩
  obtain ⟨-, hinv, hla2, hsame1, -, hgs⟩ := h1.post
  exact
    { post := by
        refine ⟨hs, by rw [hd]; exact hinv, by rw [hd]; exact hla2, fun p hp ↦ ?_, fun p hp ↦ ?_,
          by rw [hd]; exact hgs⟩
        · have hns : ¬ Source σ m (Freed V E Gv) p := fun hx ↦ hp (by
            rcases out p hx with hx | hx | hx | hx
            · exact .inl hx
            · exact .inr (.inr (.inr hx))
            · exact .inr (.inr (.inl (.inr (.inl hx))))
            · exact .inr (.inr (.inl (.inr (.inr (.inr hx))))))
          have wr : ∀ q, V.Writes E1 m1.dmem q → V.Writes E m.dmem q ∨ Source σ m (Freed V E Gv) q := fun q hq ↦ by
            rcases hwr q hq with hq | hq | hq | ⟨b, hb, hq⟩
            · exact .inl hq
            · exact .inr (.inl hq)
            · exact .inr (.inr (.inl hq))
            · exact .inr (.inr (.inr ⟨b, .inl hb, hq⟩))
          rw [hd]
          refine (hsame1 p fun hx ↦ ?_).trans (hsame p fun hx ↦ ?_)
          · rcases hx with hx | hx | (hx | hx | hx | hx) | hx
            · exact hns (h0.own p hx)
            · exact hp (.inr (.inl (hsc p hx)))
            · rcases hW p hx with hx | hx
              · exact hp (.inr (.inr (.inl (.inl hx))))
              · exact hp (.inr (.inl hx))
            · rcases wr p hx with hx | hx
              · exact hp (.inr (.inr (.inl (.inr (.inl hx)))))
              · exact hns hx
            · exact hp (.inr (.inr (.inl (.inr (.inr (.inl hx))))))
            · exact hns (giv p hx)
            · exact hns (unm p hx)
          · rcases hx with hx | hx | (hx | hx | hx | hx) | hx
            · exact hp (.inl hx)
            · exact hp (.inr (.inl hx))
            · exact hp (.inr (.inr (.inl (.inl hx))))
            · exact hp (.inr (.inr (.inl (.inr (.inl hx)))))
            · exact hp (.inr (.inr (.inl (.inr (.inr (.inl (tab p hx)))))))
            · exact hp (.inr (.inr (.inl (.inr (.inr (.inr hx))))))
            · exact hp (.inr (.inr (.inr hx)))
        · rcases out p (src p (h1.own p hp)) with hx | hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inr (.inl hx)))
          · exact .inr (.inr (.inr (.inr (.inr hx))))
      workers := ⟨h1.workers.1.trans h0.workers.1, fun hu ↦ by
        obtain ⟨⟨a1, a2⟩, a3⟩ := h0.workers.2 hu
        rw [← hn1] at a3
        obtain ⟨⟨b1, b2⟩, b3⟩ := h1.workers.2 a3
        rw [hd]
        exact ⟨⟨b1.trans a1, b2.trans a2⟩, b3⟩⟩
      own := fun p hp ↦ src p (h1.own p hp)
      live := fun b hb ↦ (h1.live b hb).elim (h0.live b) fun hx ↦ .inr fun i hi ↦ src _ (hx i hi)
      keeps := fun b hb hn ↦ by
        have hno := fun i (hi : i < b.2) ↦ not_source_of_live hla hlive hb hn hi
        have hpos : 0 < b.2 := (hla.2.2 b hb).2.2.2.2.1
        refine h1.keeps b (h0.keeps b hb hn) ?_
        rintro (hx | hx)
        · exact hno 0 hpos ((h0.out.2 b (hg b hx)).2.2 0 hpos)
        · rcases h0.lineSrc b hx with hx | hx
          · exact hn (.inr hx)
          · exact hno 0 hpos (hx 0 hpos)
      out := ⟨h1.out.1, fun b hb ↦ ⟨(h1.out.2 b hb).1, (h1.out.2 b hb).2.1, fun i hi ↦
        src _ ((h1.out.2 b hb).2.2 i hi)⟩⟩
      df := hdf
      hole := fun p hp hn ↦ by
        rw [hd]
        exact h1.hole p hp (hhole p hp hn)
      table := by rw [hd]; exact h1.table
      step := fun hx ↦ by
        have e := h0.step hx
        exact (h1.step (by rw [e]; exact hx)).trans e
      tableSrc := fun b hb i hi ↦ by
        cases dt with
        | some g => exact absurd hb List.not_mem_nil
        | none =>
          cases dt1 with
          | none => exact src _ (h1.tableSrc b hb i hi)
          | some g =>
            have e : dt2 = some g := h1.step rfl
            subst e
            exact h0.tableSrc b hb i hi
      tableOff := fun p hp ↦ by rw [hd]; exact h1.tableOff p hp
      state := by rw [hd]; exact h1.state
      on := fun cell tb off hx ↦ h1.on cell tb off (h0.on cell tb off hx)
      threads := fun T hx ↦ h1.threads T (htop T hx)
      bytes := fun p hp ↦ by
        rw [hd] at hp
        obtain ⟨hx1, hx2, hx3⟩ := h1.bytes p hp
        refine ⟨hx1, hx2, ?_⟩
        have fin : Source σ m (Freed V E Gv) p →
            V.Bytes E m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions Gv p := fun hx ↦ by
          rcases out p hx with hx | hx | hx | hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl hx))
          · exact .inl (.inr hx)
          · exact .inr (.inr (.inr hx))
        rcases hx3 with hx | hx | hx | hx
        · exact (hby p hx).2.2
        · exact fin (h0.own p hx)
        · exact fin (unm p hx)
        · exact fin (giv p hx)
      writes := fun p hp ↦ by
        rw [hd] at hp
        have fin : Source σ m (Freed V E Gv) p →
            V.Writes E m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions Gv p := fun hx ↦ by
          rcases out p hx with hx | hx | hx | hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl hx))
          · exact .inl hx
          · exact .inr (.inr (.inr hx))
        rcases h1.writes p hp with hx | hx | hx | hx
        · exact hwr p hx
        · exact fin (h0.own p hx)
        · exact fin (unm p hx)
        · exact fin (giv p hx)
      lines := h1.lines
      lineSrc := fun b hb ↦ (h1.lineSrc b hb).elim (h0.lineSrc b) fun hx ↦ .inr fun i hi ↦ src _ (hx i hi)
      same := hV.same_trans h0.same h1.same }

#guard_axioms not_source_of_live
#guard_axioms Leaves.trans

end

end ProverAsm.Contract.Prove.Form
