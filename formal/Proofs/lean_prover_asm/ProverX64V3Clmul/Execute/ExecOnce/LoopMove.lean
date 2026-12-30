module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopPut
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a call that grows one of the function's buffers

`reserve_rehash` on `stream_of` and `grow_one` on `streams` and `pops` read and write a header in the frame and replace
one block of the function's, or none, by a new one.

- `rtNow_mem`: the runtime's facts depend only on which blocks the function has;
- `rtNow_swap`: the runtime after such a call: the old block out, the new one in;
- `held_swap`: the function's other blocks and the areas of the entry keep their bytes;
- `hdr_call`: the call and its return, between two cuts.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions LiveSwap Moved)
open ProverX64V3Clmul.Execute.SegRun (Fr)

public section

section
variable [Kraken.Labels] {f : Fr} {σ' σ'' : RtState} {old new rest bl bl' : List Region} {d d1 d2 : MachineData}

/-- The function's blocks matter only as a set. -/
theorem rtNow_mem (h : f.RtNow σ' bl d) (hb : ∀ b, b ∈ bl' ↔ b ∈ bl) : f.RtNow σ' bl' d :=
  ⟨h.at', h.own, fun b ↦ by rw [h.live, hb], fun b hm ↦ h.handed b ((hb b).mp hm), h.hole, h.threads⟩

/-- A block of the function's is not empty. -/
theorem rtNow_pos (h : f.RtNow σ' bl d) {b : Region} (hb : b ∈ bl) : 0 < b.2 :=
  (h.at'.2.1.2.2 b ((h.live b).mpr (.inl hb))).2.2.2.2.1

/-- Two of the function's blocks are apart. -/
theorem rtNow_apart (h : f.RtNow σ' bl d) {x y : Region} (hx : x ∈ bl) (hy : y ∈ bl) (hne : x ≠ y) :
    Apart x.1 x.2 y.1 y.2 :=
  ProverAsm.Runtime.pairwise_of_mem (fun x y h ↦ by unfold Apart at h ⊢; omega) h.at'.2.1.2.1
    ((h.live x).mpr (.inl hx)) ((h.live y).mpr (.inl hy)) hne

omit [Kraken.Labels] in
/-- **The live blocks after a call that replaced `old`**, at most one block, by `new`. -/
theorem swap_live (hold : old.length ≤ 1) (hd : ProverAsm.Runtime.LiveDisjoint σ')
    (hpos : ∀ b ∈ old, 0 < b.2) (h : σ''.live.Perm (new ++ old.foldl List.erase σ'.live)) :
    LiveSwap σ' σ'' old new := fun b ↦ by
  show b ∈ σ''.live ↔ (b ∈ σ'.live ∧ b ∉ old) ∨ b ∈ new
  rw [h.mem_iff, List.mem_append, or_comm]
  refine or_congr ?_ Iff.rfl
  match old, hold, hpos with
  | [], _, _ => simp
  | [x], _, hpos =>
    let τ : RtState := { σ' with live := σ'.live.erase x }
    have h1 : LiveSwap σ' τ [(x.1, x.2)] [] :=
      liveSwap_erase (hpos x (List.mem_singleton_self _)) hd rfl
    exact (h1 b).trans (by simp)

/-- **The runtime after a call that replaced `old`** by `new` (`Moved`), given `G`, that owns at most what it owned,
unmapped bytes and `old`'s. -/
theorem rtNow_swap (he : f.Ok) (hrt : f.RtNow σ' (old ++ rest) d1) (hk : f.Keeps d1) {S : Nat}
    {G Rel : BitVec 64 → Prop} (hpost : RtPostRel f.rt S σ' σ'' G Rel d1 d2)
    (hown : ∀ p, σ''.own p → σ'.own p ∨ (d1.dmem.get? p).isNone ∨ InRegions old p) (hsw : LiveSwap σ' σ'' old new)
    (hmov : Moved S σ' σ'' d1 d2 old new) (hnot : ∀ b ∈ rest, b ∉ old) (hh : HoleKept d1 d2) :
    f.RtNow σ'' (new ++ rest) d2 := by
  have hpos : ∀ b ∈ old, 0 < b.2 := fun b hb ↦ rtNow_pos hrt (List.mem_append_left _ hb)
  have hold : ∀ p, InRegions old p → f.Heapish p := fun p ⟨b, hb, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    exact hrt.heapish (List.mem_append_left _ hb) i hi
  -- a block of `old` is not one of the caller's
  have hσ : ∀ b ∈ old, b ∉ f.σ.live := fun b hb hl ↦ by
    have hh := hrt.heapish (List.mem_append_left _ hb) 0 (hpos b hb)
    rcases hh with hh | hh
    · exact he.2.2.1.1 b hl 0 (hpos b hb) hh
    · have := (he.2.2.1.2.2 b hl).1 0 (hpos b hb)
      rw [Option.isNone_iff_eq_none.mp hh] at this
      cases this
  have hlive : ∀ b, b ∈ σ''.live ↔ b ∈ new ++ rest ∨ b ∈ f.σ.live := fun b ↦ by
    rw [hsw b, hrt.live b, List.mem_append, List.mem_append]
    constructor
    · rintro (⟨(h | h) | h, hn⟩ | h)
      · exact absurd h hn
      · exact .inl (.inr h)
      · exact .inr h
      · exact .inl (.inl h)
    · rintro ((h | h) | h)
      · exact .inr h
      · exact .inl ⟨.inl (.inr h), hnot b h⟩
      · exact .inl ⟨.inr h, fun hb ↦ hσ b hb h⟩
  -- a block that was the function's
  have keep : ∀ b, b ∈ old ++ rest → b ∈ σ''.live → Handed (f.S + f.F) f.σ σ'' (fun _ ↦ False) f.m0 d2 b.1 b.2 :=
    fun b hb hl ↦ by
      obtain ⟨h1, h2, h3⟩ := hrt.handed b hb
      exact ⟨(hpost.2.2.1.2.2 b hl).1, h2, fun i hi ↦ ⟨(h3 i hi).1, hpost.2.2.1.1 b hl i hi, (h3 i hi).2.2⟩⟩
  refine ⟨hpost.rtAt, fun q hq ↦ ?_, hlive, fun b hb ↦ ?_, hrt.hole.trans hh, hrt.threads.trans hpost.threads⟩
  · rcases hown q hq with h | h | h
    · exact hrt.own q h
    · exact Fr.Keeps.heapish hk h
    · exact hold q h
  · have hl := (hlive b).mpr (.inl hb)
    rcases List.mem_append.mp hb with hb | hb
    · rcases hmov with h | h
      · exact keep b (List.mem_append_left _ (h ▸ hb)) hl
      · obtain ⟨h1, h2, h3⟩ := h b hb
        refine ⟨h1, h2, fun i hi ↦ ?_⟩
        have hh : f.Heapish (b.1 + BitVec.ofNat 64 i) := by
          rcases (h3 i hi).1 with h | h | h
          · exact hrt.own _ h
          · exact Fr.Keeps.heapish hk h
          · exact hold _ h
        exact ⟨hh.elim .inl fun h ↦ .inr (.inl h), (h3 i hi).2.1, he.not_scratchRet_of_heapish hh⟩
    · exact keep b (List.mem_append_right _ hb) hl

omit [Kraken.Labels] in
/-- **The new block is none of the function's others.** -/
theorem swap_nodup (hold : old.length ≤ 1) (hnew : new.length ≤ 1) (hd : ProverAsm.Runtime.LiveDisjoint σ'')
    (hlive : σ''.live.Perm (new ++ old.foldl List.erase σ'.live)) (hpos : ∀ b ∈ rest, 0 < b.2)
    (hl : ∀ b ∈ rest, b ∈ σ'.live) (hn : (old ++ rest).Nodup) : (new ++ rest).Nodup := by
  obtain ⟨-, hr, hdis⟩ := List.nodup_append.mp hn
  have hd' : (new ++ old.foldl List.erase σ'.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
    hlive.pairwise hd fun h ↦ by unfold Apart at h ⊢; omega
  refine List.nodup_append.mpr ⟨?_, hr, fun x hx y hy he ↦ ?_⟩
  · match new, hnew with
    | [], _ => exact List.nodup_nil
    | [x], _ => exact List.nodup_singleton x
  · subst he
    have hmem : x ∈ old.foldl List.erase σ'.live := by
      match old, hold, hdis with
      | [], _, _ => exact hl x hy
      | [z], _, hdis =>
        exact (List.mem_erase_of_ne fun h ↦ hdis z (List.mem_singleton_self _) x hy h.symm).mpr (hl x hy)
    have h1 := (List.pairwise_append.mp hd').2.2 x hx x hmem
    have h2 := hpos x hy
    unfold Apart at h1
    omega

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bo old rest : List Region} {σ' σ'' : RtState}
  {d1 d2 : MachineData} {o n : Nat}

omit [Host] in
/-- The header's bytes are the frame's. -/
theorem hdr_frame (hon : o + n ≤ frameSize) {a : BitVec 64} (h : InRange (c.fr.base + BitVec.ofNat 64 o) n a) :
    ∃ j < frameSize + 8, a = c.fr.base + BitVec.ofNat 64 j ∧ o ≤ j ∧ j < o + n := by
  obtain ⟨j, hj, rfl⟩ := SegRun.inRange_addr h
  exact ⟨o + j, by omega, addr_add _ _ _, by omega, by omega⟩

/-- **The function's other blocks and the areas of the entry keep their bytes** in a call that writes a header in the
frame and the block `old`. -/
theorem held_swap (he : Entry c) (hrt : c.fr.RtNow σ' (old ++ rest) d1) (hnot : ∀ b ∈ rest, b ∉ old)
    (hd : rspOf d1 = c.fr.base) (hk : c.fr.Keeps d1) (hon : o + n ≤ frameSize)
    {Rel : BitVec 64 → Prop} (hpost : RtPostRel c.rt c.S σ' σ''
      (fun p ↦ InRange (c.fr.base + BitVec.ofNat 64 o) n p ∨ InRegions old p) Rel d1 d2)
    {a : BitVec 64} (ha : Held c rest a) : d2.dmem.get? a = d1.dmem.get? a := by
  refine hpost.2.2.2.1 _ ?_
  rcases ha with ⟨Y, hY, hin⟩ | ⟨b, m, hb, hin⟩
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    have hYm : Y ∈ old ++ rest := List.mem_append_right _ hY
    have hh := hrt.heapish hYm i hi
    obtain ⟨hmap, hnw, -⟩ := hrt.handed Y hYm
    rintro (h | h | (h | ⟨X, hX, h⟩) | h)
    · exact (hrt.safe hYm hi).1 h
    · exact he.ok.not_scratchRet_of_heapish hh (he.ok.scratch_sub hd (scratchRet_of_scratch' h))
    · obtain ⟨j, hj, e, -⟩ := hdr_frame hon h
      exact Fr.heapish_not_clean hh he.ok.frame_clean hj e
    · have hXm : X ∈ old ++ rest := List.mem_append_left _ hX
      exact Apart.not_inRange (rtNow_apart hrt hYm hXm fun e ↦ hnot Y hY (e ▸ hX)) hnw (hrt.handed X hXm).2.1 hi h
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    have hcl := he.ok.clean_of_area hb
    have hap := he.ok.area_frame hb
    have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
    rintro (h | h | (h | ⟨X, hX, h⟩) | h)
    · exact Fr.not_own_clean hrt.own hcl hi h
    · exact hcl.2.2 i hi (he.ok.scratch_out hd h)
    · obtain ⟨j, hj, e, -⟩ := hdr_frame hon h
      refine Apart.not_inRange (Apart.symm' hap) hcl.1 hfn hi ?_
      rw [e]
      exact ProverX64V3Clmul.Hints.inRange_off0 hj
    · obtain ⟨j, hj, e⟩ := SegRun.inRange_addr h
      exact Fr.heapish_not_clean (hrt.heapish (List.mem_append_left _ hX) j hj) hcl hi e.symm
    · have := hcl.mapped hk i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)

/-- **A call that grows a buffer**, its header `n` bytes at frame `o`, from a cut `A` past the dispatch to a cut `B`
without windows: `old` is the buffer's block, among the function's blocks `bo`; `hQ` gives the state at `B` from what
the callee did. -/
theorem hdr_call (he : Entry c) (hl : EoLabs c) {A B : Cut2} {mA : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hrsB : B.rs = rs2) (hlb : A.labels = labels2) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0)
    (hbA : A.bounds = frameAl) (hbB : B.bounds = frameAl) (haB : B.aliases = []) {σ : List (Nat × Sym)}
    {resM : List (Nat × Nat × Nat)} (hσ : (σ.all fun q ↦ decide (53 ≤ q.1 ∧ q.1 ≠ 156)) = true)
    (hres : (resM.all fun q ↦ decide (53 ≤ q.2.2 ∧ q.2.2 ≠ 156)) = true) {S : SState}
    {lim : List (Nat × Nat × Nat)} (hon : o + n ≤ frameSize)
    (hok : callOk2 σ [] resM A B 12 S lim [(0, o, o + n)] [] = true)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtD k c D A P g st)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InLim (A.envAt k g st.data) lim0 a ∨ c.fr.Out a ∨ Unm c.m0 a)
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hrsp1 : rspOf st1.data = c.fr.base) (hbo : ∀ b ∈ old, b ∈ bo) (hrt1 : c.fr.RtNow σ' bo st1.data)
    (hwin : ∀ r b sz, 12 ≤ r → (A.envAt k g st.data).regions[r]? = some (b, sz) → ∀ i < sz,
      ¬ σ'.own (b + BitVec.ofNat 64 i) ∧ ¬ scratch st1.data c.S (b + BitVec.ofNat 64 i) ∧
        ¬ InRegions old (b + BitVec.ofNat 64 i))
    {Stp : MachineState → Prop} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st) ⟨m, Kraken.Labels.label! l⟩)
    (hPc : Pc st1.data)
    (hQ : ∀ d2, Qc st1.data d2 → (∃ σ'', RtPostRel c.rt c.S σ' σ''
        (fun p ↦ InRange (c.fr.base + BitVec.ofNat 64 o) n p ∨ InRegions old p) (InRegions old) st1.data d2) ∧
      P' (gC σ [] resM (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtD k c D B P' g' st2) ∨ Stp st2) st1 := by
  have hrs : A.rs = baseRs ++ ([(52, 32), (156, 16)] ++ mA) := hrsA.trans (List.append_assoc _ _ _)
  have hrs' : B.rs = baseRs ++ [(52, 32), (156, 16)] := hrsB
  have h0 := region0 hrs hA
  have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
  have hfn : c.fr.base.toNat + (frameSize + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
  have hgk : ∀ d2 j, (j < 53 ∨ j = 156) → gC σ [] resM (A.envAt k g st.data) d2 j = g j := fun d2 j hj ↦ by
    have h1 : ([] : List (Reg64 × Nat)).find? (fun q ↦ q.2 == j) = none := rfl
    have h2 : resM.find? (fun q ↦ q.2.2 == j) = none := List.find?_eq_none.mpr fun q hq ↦ by
      have := of_decide_eq_true (List.all_eq_true.mp hres q hq)
      simp only [beq_iff_eq]
      omega
    have h3 : σ.lookup j = none := List.lookup_eq_none_iff.mpr fun q hq ↦ by
      have := of_decide_eq_true (List.all_eq_true.mp hσ q hq)
      simp only [bne_iff_ne, ne_eq]
      omega
    simp only [gC, h1, h2, sv, h3, Option.getD_none]
    rfl
  have hold : ∀ p, InRegions old p → c.fr.Heapish p := fun p ⟨b, hb, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    exact hrt1.heapish (hbo b hb) i hi
  -- the header is in the limits
  have hhdr : ∀ a, InRange (c.fr.base + BitVec.ofNat 64 o) n a → InLim (A.envAt k g st.data) [(0, o, o + n)] a :=
    fun a h ↦ by
      obtain ⟨j, hj, rfl, h1, h2⟩ := hdr_frame hon h
      refine ⟨_, List.mem_singleton_self _, _, _, h0, ?_, ?_⟩ <;> rw [toNat_add_ofNat _ _ (by omega)] <;>
        dsimp only <;> omega
  refine (At2.callS (Stp := Stp) (B := B) (P' := P') (H' := fun g a ↦ heap c g a ∨ D a) (Qc := Qc) hA hm hpc hspec hPc
    rfl (σ := σ) (res := []) (resM := resM) (p := 12) (lim := lim) (clim := [(0, o, o + n)]) (cp := [])
    (Rc := c.fr.rtFoot σ' st1.data (InRegions old)) hok fun st2 hq ↦ ?_).mono fun st2 h ↦ h.imp_left fun h ↦ ⟨_, h⟩
  obtain ⟨⟨σ'', hpost⟩, hP'⟩ := hQ _ hq
  refine ⟨?_, (fun x hx ↦ by cases hx), fresh2_none (B := B) (p := 12) (by rw [hrsB]; decide),
    (fun q hq ↦ by rw [haB] at hq; cases hq), fun q hq ↦ ?_, fun a ha ↦ ?_, hP'⟩
  · exact
      { frame := hpost.2.2.2.1.mono fun a h ↦ by
          rcases h with h | h | (h | h) | h
          · exact .inr (.inl (.inl h))
          · exact .inr (.inl (.inr (.inl h)))
          · exact .inl (hhdr a h)
          · exact .inr (.inl (.inr (.inr (.inl h))))
          · exact .inr (.inl (.inr (.inr (.inr h))))
        rc := fun a h ↦ by
          rcases h with h | h | h | h
          · exact (hrt1.own a h).elim (fun h ↦ .inl (.inl h)) .inr
          · exact .inl (he.ok.scratch_out hrsp1 h)
          · exact (hold a h).elim (fun h ↦ .inl (.inl h)) .inr
          · exact (Fr.Keeps.heapish hkm h).elim (fun h ↦ .inl (.inl h)) .inr
        apart := fun r b sz hr i hi h ↦ by
          have hnot : ¬ σ'.own (b + BitVec.ofNat 64 i) ∧ ¬ scratch st1.data c.S (b + BitVec.ofNat 64 i) ∧
              ¬ InRegions old (b + BitVec.ofNat 64 i) := by
            by_cases h12 : r < 12
            · have hcl := rs2_base_clean he hl hrsA hlb hA h12 hr
              exact ⟨Fr.not_own_clean hrt1.own hcl hi, fun h ↦ hcl.2.2 i hi (he.ok.scratch_out hrsp1 h),
                fun h ↦ Fr.heapish_not_clean (hold _ h) hcl hi rfl⟩
            · exact hwin r b sz (by omega) hr i hi
          rcases h with h | h | h | h
          · exact hnot.1 h
          · exact hnot.2.1 h
          · exact hnot.2.2 h
          · have := (hm.kept_ro hA.wf) _ (hA.wf.mapped r b sz hr i hi)
            rw [Option.isNone_iff_eq_none.mp h] at this
            cases this
        kept := hpost.1.2.map_rt (f := fun R a ↦ c.fr.rtFoot σ' st1.data (InRegions old) a ∧ (R a ∨ Unm c.m0 a))
            fun a h ↦ h.elim (fun h ↦ ⟨.inl h, hrt1.own a h⟩) fun h ↦ ⟨.inr (.inr (.inl h)), hold a h⟩
        saved := hpost.1.1 }
  · exact frameAl_carry (A := A) (B := B) (g := g) (d := st.data) (mB := []) hrsA (hrsB.trans (List.append_nil _).symm)
      (hgk _ 17 (.inl (by decide))) (hgk _ 156 (.inr rfl))
      (fun q hq ↦ hA.m.bounds q.1 q.2 (show q ∈ A.bounds by rw [hbA]; exact hq)) q (by rw [hbB] at hq; exact hq)
  · have fr : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim0) a ∨ heap c g a ∨ D a → _ :=
      frame_covD (A := A) (B := B) hrs hrs' hdA hdB (hgk st2.data 17 (.inl (by decide))) (d' := st2.data)
    have out : ∀ a, InLim (B.envAt k (gC σ [] resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
        heap c (gC σ [] resM (A.envAt k g st.data) st2.data) a ∨ D a →
        InLim (B.envAt k (gC σ [] resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          (heap c (gC σ [] resM (A.envAt k g st.data) st2.data) a ∨ D a) ∨ c.fr.Out a ∨ Unm c.m0 a :=
      fun a h ↦ h.imp_right .inl
    rcases ha with h | h
    · rcases inLim_append.mp h with h | h
      · rcases inLim_append.mp h with h | h
        · exact out a (fr a (.inl (inLim_append.mpr (.inl h))))
        · rcases hlim a h with h | h
          · exact out a (fr a (.inl (inLim_append.mpr (.inr h))))
          · exact .inr (.inr h)
      · refine out a (fr a (.inl (inLim_append.mpr (.inr ?_))))
        obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
        obtain rfl := List.mem_singleton.mp hq
        dsimp only at h1 h2 hb
        exact ⟨(0, 0, frameSize), List.mem_singleton_self _, b, sz, hb, by dsimp only; omega, by dsimp only; omega⟩
    · exact out a (fr a (.inr h))

#guard_axioms hdr_call
#guard_axioms rtNow_swap

end

end ProverX64V3Clmul.Execute.ExecOnce
