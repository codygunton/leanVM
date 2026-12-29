module

public import ProverAsm.Layout.X64.Build.Back.JobBytes

/-!
# New regions at an edge of the back part (x86-64)

`fresh_ext`: a cut whose regions are those from S2's end on and more: each new one read-only (bytes that the build only
reads, or of `g_powers`'
buffer) or of the bytes `Wn` of the model's buffers that a fill writes. The new regions are apart from the others, but
for two read-only ones.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

@[expose] public section

/-- The check of a cut for `fresh_ext`: its first regions, the ones among them that a walk writes, no empty region, all
of them born. -/
def extOk (B : Cut2) : Bool :=
  (B.rs.take 24 == rsE) && ((List.range 24).all fun r ↦ B.ro.contains r || [0, 4, 20, 21, 23].contains r) &&
      (B.rs.all fun q ↦ decide (0 < q.2)) &&
    (List.range B.rs.length).all B.born.contains

end

public section

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 dS d' : MachineData} {g0 g g' : Nat → BitVec 64} {W : Array Win} {bf : Bufs} {σ : RtState} {ba : BufAddrs}
      {A B : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState} {Wn : BitVec 64 → Prop}

omit [Host] in
/-- The first regions of a checked cut. -/
theorem ext_reg [Kraken.Labels] (hok : extOk B = true) {r : Nat} (hr : r < 24) : (B.regions g')[r]? = (rsE[r]?).map
    fun p ↦ (g' p.1, p.2) := by
  simp only [extOk, Bool.and_eq_true] at hok
  rw [Cut.regions_get, ← beq_iff_eq.1 hok.1.1.1, List.getElem?_take, ite_eq_left hr]

/-- **A byte of the first regions** of a checked cut, from a cut `A` with the same ones: of the start's regions or of a
kept block. -/
theorem ext_cls (hA : AtT cd m0 A P g st) (hB : BaseK T cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g st.data)
    (hAr : A.rs = rsE)
    (hAl : A.labels = labs1)
    (hok : extOk B = true) (hold : ∀ j < 264, g j = g0 j) (he : ∀ j < 264, g' j = g j) {r : Nat} {b : BitVec 64}
    {n : Nat}
    (hr : (B.regions g')[r]? = some (b, n)) (hlt : r < 24) {k : Nat} (hk : k < n) :
    InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 k) ∨ ∃ z ∈ keptB g0, InRange z.1 z.2
        (b + BitVec.ofNat 64 k) := by
  have hkb : keptB g = keptB g0 := by
    unfold keptB gbOf
    rw [hold 22 (by decide), hold 26 (by decide), hold 98 (by decide), hold 99 (by decide), hold 173 (by decide)]
  rw [← hkb]
  refine reg_cls hA hAr hAl hB (r := r) (b := b) (n := n) ?_ hk
  show (A.regions g)[r]? = some (b, n)
  rw [ext_reg hok hlt] at hr
  rw [Cut.regions_get, hAr]
  cases hq : rsE[r]? with
  | none => rw [hq] at hr; cases hr
  | some q =>
    rw [hq] at hr
    have hq1 : q.1 < 264 := by
      have : ∀ q ∈ rsE, q.1 < 264 := by decide +kernel
      exact this q (List.mem_of_getElem? hq)
    exact hr ▸ congrArg some (Prod.ext (he _ hq1).symm rfl)

/-- **New regions.** -/
theorem fresh_ext (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (H : BufMem σ0 m0 a g0 ba
    bf W σ dS)
    (hla : LiveApart σ d'.dmem) (h17 : g' 17 = Fragment.fragBase m0) (h56 : g' 56 = tb + addrOf inTaskDtpoffLabel)
    (hold : ∀ j < 264, g' j = g0 j)
    (hWn : ∀ {q}, Wn q → ∃ x ∈ ba.blocks bf, InRange x.1 x.2 q) (hok : extOk B = true)
    (hcls : ∀ {r b n}, (B.regions g')[r]? = some (b, n) → r < 24 → ∀ k < n,
      InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 k) ∨ ∃ z ∈ keptB g0,
          InRange z.1 z.2 (b + BitVec.ofNat 64 k))
    (hx : ∀ r c n, 24 ≤ r → (B.regions g')[r]? = some (c, n) → NoWrap c n ∧
      ((r ∈ B.ro ∧ ((∀ k < n, (d'.dmem.get? (c + BitVec.ofNat 64 k)).isSome ∧ ¬ (σ0.own (c + BitVec.ofNat 64 k) ∨
          Unm m0 (c + BitVec.ofNat 64 k)) ∧
          ¬ InRange (rspOf m0) 2888 (c + BitVec.ofNat 64 k) ∧ ¬ scratchRet m0 S (c + BitVec.ofNat 64 k) ∧
          ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 (c + BitVec.ofNat 64 k)) ∨ ∀ k < n, InRange (gbOf g0).1
              (gbOf g0).2 (c + BitVec.ofNat 64 k))) ∨
        (r ∉ B.ro ∧ ∀ k < n, Wn (c + BitVec.ofNat 64 k))))
    (hpw : ∀ r r2 c n c2 n2, 24 ≤ r → 24 ≤ r2 → r ≠ r2 → r ∉ B.ro → r2 ∉ B.ro → (B.regions g')[r]? = some (c, n) →
    (B.regions g')[r2]? = some
      (c2, n2) →
      Apart c n c2 n2) : Fresh2 m0 d' (fun _ ↦ True) B g' 24 := by
  have hok' := hok
  simp only [extOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true,
      List.contains_iff_mem] at hok'
  obtain ⟨⟨⟨-, hro⟩, hpos⟩, hborn⟩ := hok'
  have ap := @ProverX64V3Clmul.Trace.apart_of_not_inRange
  have hsz : ∀ {r c n}, (B.regions g')[r]? = some (c, n) → r < B.rs.length ∧ 0 < n := fun {r c n} hr ↦ by
    rw [Cut.regions_get] at hr
    cases hq : B.rs[r]? with
    | none => rw [hq] at hr; cases hr
    | some q =>
      rw [hq] at hr
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      exact ⟨(List.getElem?_eq_some_iff.1 hq).1, hpos q (List.mem_of_getElem? hq)⟩
  -- the bytes of a fill's blocks
  have wnO : ∀ {q}, Wn q → (σ0.own q ∨ Unm m0 q) ∧ (d'.dmem.get? q).isSome ∧
      ∀ z ∈ [gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)], ¬ InRange z.1 z.2 q := fun {q} hq ↦ by
    obtain ⟨x, hx, hin⟩ := hWn hq
    have hb := H.byte (List.mem_append_right [gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)] hx) hin
    exact ⟨hb.2.1, BarFix.mapped (hla.2.2 _ hb.1).1 hin, fun z hz hzq ↦
      (List.pairwise_append.1 (show ([gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)] ++ ba.blocks
          bf).Pairwise BlockApart from
        H.apart)).2.2
        z hz x hx q hzq hin⟩
  have bO : ∀ {z : BitVec 64 × Nat}, z ∈ [gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)] → ∀ {q},
      InRange z.1 z.2 q →
      z ∈ σ.live ∧ (σ0.own q ∨ Unm m0 q) := fun {z} hz {q} hq ↦
    let hb := H.byte (List.mem_append_left (ba.blocks bf) hz) hq
    ⟨hb.1, hb.2.1⟩
  have fy : ∀ {q}, σ0.own q ∨ Unm m0 q → ¬ InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q := fun hq hk ↦
      by
    obtain ⟨k1, k2, -⟩ := keep_off h hS8 hk
    exact hq.elim k1 fun hu ↦ unm_none hu k2
  -- the regions below that a walk writes
  have low : ∀ {r c n}, (B.regions g')[r]? = some (c, n) → r < 24 → r ∉ B.ro → ∀ k < n, Fragment.InFrag m0 2888
      (c + BitVec.ofNat 64 k) ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 (c + BitVec.ofNat 64 k) ∨
      ∃ z ∈ [(g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)], InRange z.1 z.2 (c + BitVec.ofNat 64 k) :=
          fun {r c n} hr hlt hnr k hk ↦ by
    have hm := (hro r hlt).resolve_left hnr
    rw [ext_reg hok hlt] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ :=
        Prod.mk.inj (Option.some.inj (show some _ = some (c, n) from hr))
    · exact .inl (by rw [show g' (17, 2896).1 = g' 17 from rfl, h17]; exact inR _ hk)
    · exact .inr (.inl (by rw [show g' (56, 1).1 = g' 56 from rfl, h56]; exact inR _ hk))
    · exact .inr (.inr ⟨(g0 98, 864), by simp, by
        rw [show g' (98, 864).1 = g' 98 from rfl, hold 98 (by decide)]; exact inR _ hk⟩)
    · exact .inr (.inr ⟨(g0 99, 648), by simp, by
        rw [show g' (99, 648).1 = g' 99 from rfl, hold 99 (by decide)]; exact inR _ hk⟩)
    · exact .inr (.inr ⟨(g0 173, 16 * nCols), by simp, by
        rw [show g' (173, 16 * nCols).1 = g' 173 from rfl, hold 173 (by decide)]; exact inR _ hk⟩)
  -- a new region against one below
  have lowA : ∀ {r c n r2 c2 n2}, 24 ≤ r → (B.regions g')[r]? = some (c, n) → (B.regions g')[r2]? = some (c2, n2) →
      r2 < 24 → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart c n c2 n2 := fun {r c n r2 c2 n2} h24 hr hr2 hlt hor ↦ (ap (hsz hr2).2 (hsz hr).2 fun k hk hin ↦ by
    obtain ⟨k', hk', e⟩ := inRange_eq hin
    rcases (hx r c n h24 hr).2 with ⟨hrr, hc | hc⟩ | ⟨-, hc⟩
    · obtain ⟨-, f1, f2, f2', f3⟩ := hc k hk
      rcases low hr2 hlt (hor.resolve_left fun hn ↦ hn hrr) k' hk' with hy | hy | ⟨z, hz, hy⟩ <;> rw [← e] at hy
      · have h1 := h.rtPre.1.1
        have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
        have hf := h.frame.inFrag_iff.1 hy
        by_cases hlo : (rspOf m0).toNat ≤ (c + BitVec.ofNat 64 k).toNat
        · exact f2 ((frame_iff h).2 (by omega))
        · refine f2' ?_
          unfold scratchRet
          rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
          omega
      · exact f3 hy
      · exact f1 (bO (List.mem_cons_of_mem _ hz) hy).2
    · have hb := hc k hk
      obtain ⟨-, ho⟩ := bO List.mem_cons_self hb
      rcases low hr2 hlt (hor.resolve_left fun hn ↦ hn hrr) k' hk' with hy | hy | ⟨z, hz, hy⟩ <;> rw [← e] at hy
      · exact (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) ho)).1
          hy
      · exact (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T)
          ho)).2.1 hy
      · exact (List.pairwise_cons.1 H.apart).1 z (List.mem_append_left (ba.blocks bf) hz) _ hb hy
    · obtain ⟨w1, -, w3⟩ := wnO (hc k hk)
      rcases hcls hr2 hlt k' hk' with hy | ⟨z, hz, hy⟩ <;> rw [← e] at hy
      · exact fy w1 hy
      · exact w3 z hz hy).symm
  -- a fill's region against a new read-only one
  have newA : ∀ {r c n r2 c2 n2}, 24 ≤ r → 24 ≤ r2 → r ∉ B.ro → r2 ∈ B.ro → (B.regions g')[r]? = some (c, n) →
      (B.regions g')[r2]? = some (c2, n2) →
      Apart c n c2 n2 := fun {r c n r2 c2 n2} h24 h242 hr1 hr2' hr hr2 ↦ (ap (hsz hr2).2 (hsz hr).2 fun k hk hin ↦ by
    obtain ⟨k', hk', e⟩ := inRange_eq hin
    have hw := ((hx r c n h24 hr).2.resolve_left fun hn ↦ hr1 hn.1).2 k hk
    obtain ⟨w1, -, w3⟩ := wnO hw
    rcases (hx r2 c2 n2 h242 hr2).2 with ⟨-, hc | hc⟩ | ⟨hn, -⟩
    · exact (hc k' hk').2.1 (e ▸ w1)
    · exact w3 _ List.mem_cons_self (e ▸ hc k' hk')
    · exact hn hr2').symm
  intro r hr c n hrb
  have hlt := (hsz hrb).1
  refine ⟨fun k hk ↦ ?_, (hx r c n hr hrb).1, fun r2 c2 n2 hne hr2 hor ↦ ?_, fun hn ↦ absurd (hborn r hlt) hn,
      fun _ _ _ ↦ .inl trivial⟩
  · rcases (hx r c n hr hrb).2 with ⟨-, hc | hc⟩ | ⟨-, hc⟩
    · exact (hc k hk).1
    · exact BarFix.mapped (hla.2.2 _ (bO List.mem_cons_self (hc k hk)).1).1 (hc k hk)
    · exact (wnO (hc k hk)).2.1
  · by_cases h2 : r2 < 24
    · exact lowA hr hrb hr2 h2 hor
    · by_cases ha : r ∈ B.ro
      · exact (newA (Nat.not_lt.1 h2) hr (hor.resolve_left fun hn ↦ hn ha) ha hr2 hrb).symm
      · by_cases hb : r2 ∈ B.ro
        · exact newA hr (Nat.not_lt.1 h2) ha hb hrb hr2
        · exact hpw r r2 c n c2 n2 hr (Nat.not_lt.1 h2) (Ne.symm hne) ha hb hrb hr2

end

end

#guard_axioms fresh_ext

end ProverAsm.Layout.X64.Build.Back
