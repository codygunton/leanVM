module

public import ProverX64V3Clmul.Hints.Insert.GrowZero

/-!
# `Index::insert`'s growth: its calls (x86-64)

Each call of the growth (`calloc`, `free`, `Index::insert` itself) is at a cut whose regions are
`base5` and maybe a window (region `5`) into a tracked block, RSP `80` below the entry's.

- `gc_pre`: the runtime's precondition at the call.
- `gc_callEff`: the callee's `RtPost` as `At2.call`'s `CallEff`, its gifts `Gc` outer memory or not
  data memory at the entry and apart from the cut's regions.
- `gc_after`: the growth's context after the call, with new live blocks and tracked blocks.
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

set_option Elab.async false

public section

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ σc σ' : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat} {Q : RtState → Prop} {bs : List Region}

/-- The runtime's state at a cut of the growth. -/
structure At (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index) (m0 : MachineData)
    (Q : RtState → Prop) (bs : List Region) (σc : RtState) (d : MachineData) : Prop where
  q : Q σc
  f : Frame rt σ σc (WrI S m0) (GI m0 (hc.blocks t.slots.size)) m0 d
  live : BlocksLive σc d.dmem bs
  no : NotOwned σc [(aOf m0, indexBytes)]
  map : Mapped d.dmem (aOf m0) indexBytes
  hole : HoleKept m0 d

theorem GC.at {d : MachineData} (gc : GC rt S σ hc t m0 Q bs d) :
    ∃ σc, At rt S σ hc t m0 Q bs σc d := by
  obtain ⟨σc, a, b, c, e, f, g⟩ := gc.run
  exact ⟨σc, a, b, c, e, f, g⟩

/-- **The runtime's precondition at a call** of the growth. -/
theorem gc_pre {d : MachineData} (gc : GC rt S σ hc t m0 Q bs d) (ha : At rt S σ hc t m0 Q bs σc d)
    (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 insertFrame) : RtPre rt S σc d :=
  RtPre.of_frame_down gc.pre.1 ha.f hr (by omega) fun p hp hsr ↦ gc.stkGI hsr hp

/-- A byte of the entry's stack is data memory at every cut. -/
theorem gc_stk_map {d : MachineData} (gc : GC rt S σ hc t m0 Q bs d) (ha : At rt S σ hc t m0 Q bs σc d) {p : BitVec 64}
    (hp : scratchRet m0 (S + insertFrame) p) : (d.dmem.get? p).isSome = true :=
  ha.f.kept_at (mapped_at gc.pre.1.1.2.2 hp) (gc.pre.1.2.2.2.1 p hp) (gc.stkGI hp)

/-- What is no data memory at a cut was none at the entry, or was the runtime's or in an old block. -/
theorem At.none_src {d : MachineData} (ha : At rt S σ hc t m0 Q bs σc d) {p : BitVec 64} (h : (d.dmem.get? p).isNone = true) :
    σ.own p ∨ Unm m0 p ∨ InRegions (hc.blocks t.slots.size) p := by
  rcases ha.f.none_at h with (h' | h' | h') | h'
  · exact .inl h'
  · exact absurd h (not_isNone_of_isSome (mapped_at ha.map h'))
  · exact .inr (.inr h')
  · exact .inr (.inl h')

/-- **A growth cut's regions**: `base5`'s, or a window (region `5`). -/
theorem cut_regions {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hrs : c.rs.take 5 = base5)
    (hlen : c.rs.length ≤ 6) (hB : B5 m0 g) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (c.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = rspOf m0 - 80#64 ∧ n = 88) ∨ (r = 1 ∧ b = aOf m0 ∧ n = 56) ∨
      (2 ≤ r ∧ n = 8 ∧ ∃ l ∈ syms, b = gotAddr l) ∨ r = 5 := by
  by_cases hr : r < 5
  · rcases base5_regions hrs hB hr h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · have h' : (c.rs[r]?).map (fun p ↦ (g p.1, p.2)) = some (b, n) := by
      rw [← Cut.regions_get]; exact h
    obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp h'
    have := (List.getElem?_eq_some_iff.mp hx).1
    exact .inr (.inr (.inr (by omega)))

/-- **A call of the growth as `At2.call`'s `CallEff`**: the callee's `RtPost` from the call `d1`, RSP
`80` below the entry's, its gifts `Gx` in the callee's ranges `clim` and `Gc` outer memory or not
data memory at the entry and apart from the cut's regions; a window (region `5`) inside the tracked
blocks. -/
theorem gc_effX {c B : Cut2} {g g' : Nat → BitVec 64} {d0 d1 d2 : MachineData} {p : Nat}
    {clim : List (Nat × Nat × Nat)} {Gx Gc Gr : BitVec 64 → Prop}
    (hrs : c.rs.take 5 = base5) (hlen : c.rs.length ≤ 6) (hB : B5 m0 g)
    (h5 : ∀ b n, (c.envAt k g d0).regions[5]? = some (b, n) → ∀ i < n,
      InRegions bs (b + BitVec.ofNat 64 i))
    (gc : GC rt S σ hc t m0 Q bs d1) (ha : At rt S σ hc t m0 Q bs σc d1)
    (hr : rspOf d1 = rspOf m0 - BitVec.ofNat 64 insertFrame)
    (hpost : RtPostRel rt S σc σ' (fun a ↦ Gx a ∨ Gc a) Gr d1 d2)
    (hGr : ∀ a, Gr a → Gc a ∧ ((σ.own a ∨ InRegions (hc.blocks t.slots.size) a) ∨ Unm m0 a))
    (hGx : ∀ a, Gx a → InLim (c.envAt k g d0) clim a)
    (hGo : ∀ a, Gc a → OutI S σ m0 (hc.blocks t.slots.size) a ∨ Unm m0 a)
    (hGap : ∀ (r : Nat) b n, (c.envAt k g d0).regions[r]? = some (b, n) → ∀ i < n,
      ¬ Gc (b + BitVec.ofNat 64 i)) :
    CallEff (c.envAt k g d0) (OutI S σ m0 (hc.blocks t.slots.size)) m0 B g' p clim
      (fun a ↦ σc.own a ∨ scratch d1 S a ∨ Gc a ∨ (d1.dmem.get? a).isNone) d1 d2
      (RelI σ (hc.blocks t.slots.size)) := by
  have G := gc.geo
  have hrt := gc.pre.1
  have hs : S + insertFrame ≤ (rspOf m0).toNat := hrt.1.1
  have hcs : ∀ {q}, scratch d1 S q → InRange (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)) S q ∧
      scratchRet m0 (S + insertFrame) q := fun h ↦ callee_scratch hr hs hrt.1.2.1 h
  refine ⟨hpost.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hb i hi h ↦ ?_,
    KeptOff.map_rt hpost.1.2 fun a h ↦ ?_, hpost.1.1⟩
  · rcases h with h | h | (h | h) | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hGx a h)
    · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  · rcases h with h | h | h | h
    · rcases ha.f.2.2.2.2.1 a h with h' | h' | h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
      · exact absurd h (ha.no a ⟨_, List.mem_singleton_self _, h'⟩)
      · exact .inl (.inr (.inr h'))
    · exact .inl (.inr (.inl (hcs h).1))
    · exact hGo a h
    · rcases ha.none_src h with h | h | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr (.inr h))
  · have hg := hGap r b n hb i hi
    rcases cut_regions hrs hlen hB hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, l, hl, rfl⟩ | rfl
    · have hq := frame_stack G (inRange_off0 hi)
      rcases h with h | h | h | h
      · exact gc.stk_not_own ha.f hq.1 h
      · exact hq.2.1 (hcs h).1
      · exact hg h
      · exact not_isNone_of_isSome (gc_stk_map gc ha hq.1) h
    · have hq : InRange (aOf m0) indexBytes (aOf m0 + BitVec.ofNat 64 i) := inRange_off0 hi
      rcases h with h | h | h | h
      · exact ha.no _ ⟨_, List.mem_singleton_self _, hq⟩ h
      · exact (gc.stk_apart (hcs h).2).1 hq
      · exact hg h
      · exact not_isNone_of_isSome (ha.map i hi) h
    · have hl' := syms_rt hl
      rcases h with h | h | h | h
      · exact (ha.f.2.2.2.2.2.1.1 l hl').2.2 i hi h
      · exact hrt.2.2.2.2.2 l hl' i hi (hcs h).2
      · exact hg h
      · exact not_isNone_of_isSome ((ha.f.2.2.2.2.2.1.1 l hl').1.1 i hi) h
    · obtain ⟨x, hx, hq⟩ := h5 b n hb i hi
      rcases h with h | h | h | h
      · exact not_own_of_live ha.f.2.2.1 (ha.live x hx).1 hq h
      · exact (gc.stk_apart (hcs h).2).2 ⟨x, hx, hq⟩
      · exact hg h
      · exact not_isNone_of_isSome (mapped_at (ha.live x hx).2.1 hq) h
  · rcases h with h | h
    · refine ⟨.inl h, ?_⟩
      rcases ha.f.2.2.2.2.1 a h with h' | h' | h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
      · exact absurd h (ha.no a ⟨_, List.mem_singleton_self _, h'⟩)
      · exact .inl (.inr h')
    · exact ⟨.inr (.inr (.inl (hGr a h).1)), (hGr a h).2⟩

/-- `gc_effX` without gifts in the callee's ranges. -/
theorem gc_eff {c B : Cut2} {g g' : Nat → BitVec 64} {d0 d1 d2 : MachineData} {p : Nat}
    {clim : List (Nat × Nat × Nat)} {Gc Gr : BitVec 64 → Prop}
    (hrs : c.rs.take 5 = base5) (hlen : c.rs.length ≤ 6) (hB : B5 m0 g)
    (h5 : ∀ b n, (c.envAt k g d0).regions[5]? = some (b, n) → ∀ i < n,
      InRegions bs (b + BitVec.ofNat 64 i))
    (gc : GC rt S σ hc t m0 Q bs d1) (ha : At rt S σ hc t m0 Q bs σc d1)
    (hr : rspOf d1 = rspOf m0 - BitVec.ofNat 64 insertFrame)
    (hpost : RtPostRel rt S σc σ' Gc Gr d1 d2)
    (hGr : ∀ a, Gr a → Gc a ∧ ((σ.own a ∨ InRegions (hc.blocks t.slots.size) a) ∨ Unm m0 a))
    (hGo : ∀ a, Gc a → OutI S σ m0 (hc.blocks t.slots.size) a ∨ Unm m0 a)
    (hGap : ∀ (r : Nat) b n, (c.envAt k g d0).regions[r]? = some (b, n) → ∀ i < n,
      ¬ Gc (b + BitVec.ofNat 64 i)) :
    CallEff (c.envAt k g d0) (OutI S σ m0 (hc.blocks t.slots.size)) m0 B g' p clim
      (fun a ↦ σc.own a ∨ scratch d1 S a ∨ Gc a ∨ (d1.dmem.get? a).isNone) d1 d2
      (RelI σ (hc.blocks t.slots.size)) := by
  have e : (fun a ↦ False ∨ Gc a) = Gc := funext fun x ↦ false_or (Gc x)
  exact gc_effX hrs hlen hB h5 gc ha hr (e ▸ hpost) hGr (fun _ h ↦ h.elim) hGo hGap

/-- **The `Index` after a call** whose gifts miss it: not the runtime's. -/
theorem gc_no_after {d1 d2 : MachineData} {Gc Gr : BitVec 64 → Prop}
    (ha : At rt S σ hc t m0 Q bs σc d1)
    (hpost : RtPostRel rt S σc σ' Gc Gr d1 d2)
    (hGi : ∀ q, InRange (aOf m0) indexBytes q → ¬ Gc q) : NotOwned σ' [(aOf m0, indexBytes)] := by
  rintro q ⟨r, hr, hq⟩ ho
  rw [List.mem_singleton] at hr
  subst hr
  rcases hpost.2.2.2.2.1 q ho with h | h | h
  · exact ha.no q ⟨_, List.mem_singleton_self _, hq⟩ h
  · exact not_isNone_of_isSome (mapped_at ha.map hq) h
  · exact hGi q hq h

/-- **Blocks live after a call** that keeps them live. -/
theorem gc_live_after {d1 d2 : MachineData} {Gc Gr : BitVec 64 → Prop}
    (ha : At rt S σ hc t m0 Q bs σc d1) (hpost : RtPostRel rt S σc σ' Gc Gr d1 d2) {bs' : List Region}
    (hsub : ∀ b ∈ bs', b ∈ bs) (hl : ∀ b ∈ bs', b ∈ σ'.live) : BlocksLive σ' d2.dmem bs' :=
  fun b hb ↦ ⟨hl b hb, (hpost.2.2.1.2.2 b (hl b hb)).1, (ha.live b (hsub b hb)).2.2⟩

/-- **The `Index` after a call** that releases none of it: data memory. -/
theorem gc_map_after {d1 d2 : MachineData} {Gc Gr : BitVec 64 → Prop} (ha : At rt S σ hc t m0 Q bs σc d1)
    (hpost : RtPostRel rt S σc σ' Gc Gr d1 d2) (hGi : ∀ q, InRange (aOf m0) indexBytes q → ¬ Gr q) :
    Mapped d2.dmem (aOf m0) indexBytes :=
  fun i hi ↦ hpost.1.2 _ (fun h ↦ h.elim (ha.no _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩) (hGi _ (inRange_off0 hi)))
    (ha.map i hi)

/-- **A handed-out block is apart** from the entry's stack, the `Index` and the tracked blocks. -/
theorem gc_handed {d1 : MachineData} (gc : GC rt S σ hc t m0 Q bs d1)
    (ha : At rt S σ hc t m0 Q bs σc d1) {b : BitVec 64} {N : Nat} (hN : 0 < N) (hnw : NoWrap b N)
    (hpos : ∀ r ∈ bs, 0 < r.2)
    (hb : ∀ i < N, σc.own (b + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (b + BitVec.ofNat 64 i)).isNone) :
    Disjoint (stackRegion m0 (S + insertFrame) :: (aOf m0, indexBytes) :: (b, N) :: bs) := by
  have hnew : ∀ r ∈ stackRegion m0 (S + insertFrame) :: (aOf m0, indexBytes) :: bs,
      Apart b N r.1 r.2 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · refine handed_apart hN (by unfold stackRegion; omega) hb fun i hi ↦ ?_
      have hsr : scratchRet m0 (S + insertFrame)
          ((stackRegion m0 (S + insertFrame)).1 + BitVec.ofNat 64 i) := inRange_off0 hi
      exact ⟨gc_stk_map gc ha hsr, gc.stk_not_own ha.f hsr⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact handed_apart hN (show 0 < 56 by decide) hb fun i hi ↦
        ⟨ha.map i hi, ha.no _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩⟩
    · exact handed_apart hN (hpos r hr) hb fun i hi ↦ ⟨(ha.live r hr).2.1 i hi,
        not_own_of_live ha.f.2.2.1 (ha.live r hr).1 (inRange_off0 hi)⟩
  exact disjoint_perm (List.perm_middle (l₁ := [stackRegion m0 (S + insertFrame),
    (aOf m0, indexBytes)])).symm (disjoint_cons gc.apart hnw hnew)

/-- **Memory a call keeps**: the `Index` and the tracked blocks, but its gifts. -/
theorem gc_keep {d1 d2 : MachineData} {Gc Gr : BitVec 64 → Prop}
    (gc : GC rt S σ hc t m0 Q bs d1) (ha : At rt S σ hc t m0 Q bs σc d1)
    (hr : rspOf d1 = rspOf m0 - BitVec.ofNat 64 insertFrame)
    (hpost : RtPostRel rt S σc σ' Gc Gr d1 d2) {q : BitVec 64}
    (hq : InRange (aOf m0) indexBytes q ∨ InRegions bs q) (hg : ¬ Gc q) :
    d2.dmem.get? q = d1.dmem.get? q := by
  have hns : ¬ scratch d1 S q := fun hs ↦ by
    have := gc.stk_apart (callee_scratch hr gc.pre.1.1.1 gc.pre.1.1.2.1 hs).2
    rcases hq with hq | hq
    · exact this.1 hq
    · exact this.2 hq
  rcases hq with hq | ⟨r, hr', hq⟩
  · exact post_keeps hpost (mapped_at ha.map hq)
      (ha.no q ⟨_, List.mem_singleton_self _, hq⟩) hns hg
  · exact post_keeps hpost (mapped_at (ha.live r hr').2.1 hq)
      (not_own_of_live ha.f.2.2.1 (ha.live r hr').1 hq) hns hg

/-- **The growth's context after a call**: the old slots kept (live, not given). -/
theorem gc_after {d1 d2 : MachineData} {Gc Gr : BitVec 64 → Prop} {Q' : RtState → Prop}
    {bs' : List Region} (gc : GC rt S σ hc t m0 Q bs d1) (ha : At rt S σ hc t m0 Q bs σc d1)
    (hr : rspOf d1 = rspOf m0 - BitVec.ofNat 64 insertFrame)
    (hpost : RtPostRel rt S σc σ' Gc Gr d1 d2) (hGr : ∀ p, Gr p → Gc p) (hdf : d2.df = false)
    (hG : ∀ p, Gc p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ GI m0 (hc.blocks t.slots.size) p)
    (hQ : Q' σ') (hbl : BlocksLive σ' d2.dmem bs') (hno : NotOwned σ' [(aOf m0, indexBytes)]) (hma : Mapped d2.dmem (aOf m0) indexBytes)
    (hsrc : ∀ p, InRegions bs' p → σ.own p ∨ Unm m0 p ∨ InRegions (hc.blocks t.slots.size) p)
    (hap : Disjoint (stackRegion m0 (S + insertFrame) :: (aOf m0, indexBytes) :: bs'))
    (hsl : (hc.slots, 16 * t.slots.size) ∈ bs)
    (hGs : ∀ q, InRange hc.slots (16 * t.slots.size) q → ¬ Gc q) (hh : HoleKept d1 d2) :
    GC rt S σ hc t m0 Q' bs' d2 :=
  ⟨gc.pre, gc.grow, hdf, ⟨σ', hQ, Frame.after_call ha.f hr gc.pre.1.1.1 hpost hGr hG, hbl, hno, hma,
    ha.hole.trans hh⟩, hsrc,
    hap, slots_of_agree gc.oldS fun q hq ↦ post_keeps hpost (mapped_at (ha.live _ hsl).2.1 hq)
      (not_own_of_live ha.f.2.2.1 (ha.live _ hsl).1 hq)
      (fun hs ↦ (gc.stk_apart (callee_scratch hr gc.pre.1.1.1 gc.pre.1.1.2.1 hs).2).2 ⟨_, hsl, hq⟩)
      (hGs q hq)⟩

end

end ProverX64V3Clmul.Hints.Insert
