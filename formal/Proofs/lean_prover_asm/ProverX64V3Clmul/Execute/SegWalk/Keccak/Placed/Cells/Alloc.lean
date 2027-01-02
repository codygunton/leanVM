module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Next
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: `malloc` and `free`

- `malloc_call`: a call leaf of `malloc(sz)` from a cut of the cells' walk to the cut after it:
  RAX (ghost `j`) null and the state as before, or a block of `sz` bytes added to `T`;
- `free_call`: a call leaf of `free` of a block of `T` (region `4`, 16 bytes), taken back.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {q : PC}

/-- **A call of `malloc(sz)`** (see the module's docstring). -/
theorem malloc_call (hp : KOn ρ k q.r.c q.la) (hR : ReadsOff q.r.c.toHCtx ((q.la, 24) :: rowBlocks q.r.c.rs ++ q.hk.block lanesBytes)) (hrm : SegWalk.Room ρ q.r.s 1 1)
    (H : OpPre q.r.c) (hb : q.r.c.rt.budget ≤ q.r.c.S) (P : q.r.Loc)
    {A B : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = rs0 ++ (28, 8) :: more) (hr15A : A.S.reg .r15 = some (.var 15))
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k A Q g st) (h28 : g 28 = gotAddr "free") {T : List Region}
    (hmore : ∀ p ∈ more, (g p.1, p.2) ∈ T)
    (h4 : ∀ b n, (A.envAt k g st.data).regions[4]? = some (b, n) → (b, n) ∈ T ∧ n = 16)
    (S0 : q.St T st.data) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" i)) (hi : B.i = i)
    {j : Nat} {lim : List (Nat × Nat × Nat)} {pre : List (Reg64 × Sym)} {pw : List Write}
    (hck : callChk [] [(.rax, j)] [] A B B.rs.length S lim [] pre pw = true)
    (hlim : ∀ x ∈ lim, x ∈ limB) (hr15S : S.reg .r15 = some (.var 15)) (hal : B.aliases = [])
    {sz : Nat} (hsz : 0 < sz) (hrdi : (reg st1.data .rdi).toNat = sz)
    {Q' : (Nat → BitVec 64) → MachineData → Prop}
    (hQ' : ∀ (st2 : MachineState),
      (reg st2.data .rax = 0 ∧ q.St T st2.data ∧ Host.refuses) ∨
        (reg st2.data .rax ≠ 0 ∧ q.St (T ++ [(reg st2.data .rax, sz)]) st2.data) →
      Q' (gC [] [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually ρ.tr (fun st2 ↦
      q.r.At k B Q' (gC [] [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2 ∨ ρ.Stp st2)
      st1 := by
  obtain ⟨σ1, h1, tb1, hk', M, hown, hTb⟩ := S0
  have hck' := hck
  simp only [callChk, Bool.and_eq_true] at hck'
  obtain ⟨⟨⟨⟨⟨⟨⟨hok, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hrspS⟩ := hck'
  have hwl : writesWithin S lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2
  have hrspS' : S.reg .rsp = some (.ptr 0 0) := by simpa using hrspS
  obtain ⟨hr1, hk1, hso1, SC, hr15', -⟩ :=
    St_callPre (q := q) H hrs hr15A hA M h4 hm hwl hlim hrspS' hr15S
  obtain ⟨hg, -, -⟩ := hA.p
  have hreg := RC.regions_gh (k := k) hrs hg (d := st.data)
  rw [List.map_cons, h28] at hreg
  have hmore' : ∀ b ∈ more.map (fun p ↦ (g p.1, p.2)), b ∈ T := fun b hb ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    exact hmore p hp
  have hU := M.under hp hR hrm
  have hE : q.r.c.rt = ρ.rt := hp.hin.rt
  have hFn := hp.ok.malloc q.r.c.S (hE ▸ hb) σ1
  rw [← hE] at hFn
  refine callRtM P hrs hA hm hpc hi hck (specOrStop_rsp (RowKit.specOrStop_of hFn))
    ⟨⟨SC.rt, by rw [hrdi]; exact hsz, (by call_rule SC.df)⟩, hp.hin.onStk hr1⟩ (fun m2 hq ↦ ?_) fun st2 hq ↦ ?_
  · obtain ⟨⟨⟨σ2, hal2⟩, hdf2⟩, -⟩ := hq
    exact ⟨hdf2, ⟨hal2.1.1.1, hU.hin.kept hU.full SC.rt hal2.1⟩, chg_rt M hown hA.kept hk1 hr1 hal2.1 hreg hmore' (fun _ h ↦ h.elim)⟩
  refine ⟨fresh2_none le_rfl, (fun x hx ↦ by rw [hal] at hx; cases hx), hQ' st2 ?_⟩
  obtain ⟨⟨⟨σ2, hrt, hcase, hhkA⟩, hdf2⟩, hrsp2⟩ := hq
  rw [hrdi] at hcase
  rcases hcase with ⟨h0, hlv, hr⟩ | ⟨hne, hd, -, hlv⟩
  · refine .inl ⟨h0, ?_, hr⟩
    have := St_call (q := q) (old := []) (new := []) H M hown hTb hA.kept hk1 hso1 hr1 hr15'
      hrt (hU.hin.kept hU.full SC.rt hrt) (fun _ h ↦ h.elim) hrsp2 hdf2 (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ by cases h)
      (fun b ↦ by rw [hlv]; simp) (fun _ h ↦ by cases h) ⟨(fun _ h ↦ by cases h), List.Pairwise.nil⟩
      hhkA
    rwa [tempsAfter_nil, List.append_nil] at this
  · refine .inr ⟨hne, ?_⟩
    have := St_call (q := q) (old := []) (new := [(reg st2.data .rax, sz)]) H M hown hTb hA.kept
      hk1 hso1 hr1 hr15' hrt (hU.hin.kept hU.full SC.rt hrt) (fun _ h ↦ h.elim) hrsp2 hdf2 (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
      (fun _ h ↦ by cases h) (fun b ↦ by rw [hlv]; simp [or_comm])
      (fun b hb ↦ by
        rw [List.mem_singleton.1 hb]
        exact ⟨hd, hsz⟩)
      ⟨fun b hb ↦ by rw [List.mem_singleton.1 hb]; exact hd.2.1, List.pairwise_singleton _ _⟩
      hhkA
    rwa [tempsAfter_nil] at this

/-- **A call of `free` of the block `(b, 16)` of `T`** (region `4`, its first block), from a cut
of the cells' walk: the block taken back. -/
theorem free_call (hp : KOn ρ k q.r.c q.la) (hR : ReadsOff q.r.c.toHCtx ((q.la, 24) :: rowBlocks q.r.c.rs ++ q.hk.block lanesBytes)) (hrm : SegWalk.Room ρ q.r.s 1 1)
    (H : OpPre q.r.c) (hb : q.r.c.rt.budget ≤ q.r.c.S) (P : q.r.Loc)
    {A B : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = rs0 ++ (28, 8) :: (47, 16) :: more) (hr15A : A.S.reg .r15 = some (.var 15))
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k A Q g st) (h28 : g 28 = gotAddr "free") (hmore : more = [])
    {eb : List Region} (h47 : g 47 ≠ 0) (S0 : q.St ((g 47, 16) :: eb) st.data) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i)) (hi : B.i = i)
    {lim : List (Nat × Nat × Nat)} {pre : List (Reg64 × Sym)} {pw : List Write}
    (hck : callChk [] [] [] A B B.rs.length S lim [(4, 0, 16)] pre pw = true)
    (hlim : ∀ x ∈ lim, x ∈ limB) (hr15S : S.reg .r15 = some (.var 15))
    (hrdiS : S.reg .rdi = some (.ptr 4 0)) (hal : B.aliases = [])
    {Q' : (Nat → BitVec 64) → MachineData → Prop}
    (hQ' : ∀ (st2 : MachineState), q.St eb st2.data →
      Q' (gC [] [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually ρ.tr (fun st2 ↦
      q.r.At k B Q' (gC [] [] [] (A.envAt k g st.data) st2.data) st2 ∨ ρ.Stp st2) st1 := by
  subst hmore
  obtain ⟨σ1, h1, tb1, hk', M, hown, hTb⟩ := S0
  have hck' := hck
  simp only [callChk, Bool.and_eq_true] at hck'
  obtain ⟨⟨⟨⟨⟨⟨⟨hok, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hrspS⟩ := hck'
  have hwl : writesWithin S lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2
  have hrspS' : S.reg .rsp = some (.ptr 0 0) := by simpa using hrspS
  obtain ⟨hg, -, -⟩ := hA.p
  set E := A.envAt k g st.data with hE
  have hreg := RC.regions_gh (k := k) hrs hg (d := st.data)
  simp only [List.map_cons, List.map_nil, h28] at hreg
  have hb4 : E.base 4 = g 47 := Env.base_eq (by rw [hreg]; rfl)
  have hmemT : (g 47, 16) ∈ (g 47, 16) :: eb := List.mem_cons_self
  have h4 : ∀ b n, E.regions[4]? = some (b, n) → (b, n) ∈ (g 47, 16) :: eb ∧ n = 16 := by
    intro b n hb
    rw [hreg] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨hmemT, rfl⟩
  obtain ⟨hr1, hk1, hso1, SC, hr15', -⟩ :=
    St_callPre (q := q) H hrs hr15A hA M h4 hm hwl hlim hrspS' hr15S
  have hrdi : reg st1.data .rdi = g 47 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdiS]
    show E.base 4 + BitVec.ofInt 64 0 = _
    rw [hb4]
    exact BitVec.add_zero _
  have hTL : (g 47, 16) ∈ (q.la, 24) :: hk'.block lanesBytes ++ ((g 47, 16) :: eb) :=
    List.mem_append_right _ hmemT
  obtain ⟨hmap, hnw, -⟩ := M.mapped _ hTL
  dsimp only at hmap hnw
  have hlive : (g 47, 16) ∈ σ1.live := (M.live _ (List.mem_append_right _ hmemT)).1
  have hmore' : ∀ b ∈ [(g 47, 16)], b ∈ (g 47, 16) :: eb := fun b hb ↦ by
    rw [List.mem_singleton.1 hb]; exact hmemT
  have hreg' : E.regions = (q.r.c.R - 8#64, 2808) :: (q.r.c.sa, 272) :: (gotAddr "malloc", 8) ::
      (gotAddr "free", 8) :: [(g 47, 16)] := hreg
  have hG4 : ∀ a, InRange (g 47) 16 a → InLim E [(4, 0, 16)] a := fun a ha ↦ by
    have hb := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 ha
    exact ⟨_, List.mem_singleton_self _, g 47, 16, by rw [hreg]; rfl, by dsimp only; omega,
      by dsimp only; omega⟩
  have hE : q.r.c.rt = ρ.rt := hp.hin.rt
  have hFn := hp.ok.free q.r.c.S (hE ▸ hb) σ1 16
  rw [← hE] at hFn
  obtain ⟨-, hstk, hnF, hkr⟩ := M.free_in hp hR hrm SC.toSegOn hr1 hmemT
  refine callRtM P hrs hA hm hpc hi hck (specOrStop_rsp (RowKit.specOrStop_of hFn))
    ⟨⟨SC.rt, by rw [hrdi]; exact hlive, by rw [hrdi]; exact hstk, (by call_rule SC.df), by rw [hrdi]; exact hnF⟩, hp.hin.onStk hr1⟩ (fun m2 hq ↦ ?_) fun st2 hq ↦ ?_
  · obtain ⟨⟨⟨σ2, hcase⟩, hdf2⟩, -⟩ := hq
    rw [hrdi] at hcase
    rcases hcase with ⟨h0, -⟩ | ⟨-, hrt, -⟩
    · exact (h47 h0).elim
    · exact ⟨hdf2, ⟨hrt.1.1, hkr hrt⟩, chg_rt M hown hA.kept hk1 hr1 hrt hreg' hmore' hG4⟩
  refine ⟨fresh2_none le_rfl, (fun x hx ↦ by rw [hal] at hx; cases hx), hQ' st2 ?_⟩
  obtain ⟨⟨⟨σ2, hcase, hhkF⟩, hdf2⟩, hrsp2⟩ := hq
  rw [hrdi] at hcase
  rcases hcase with ⟨h0, -⟩ | ⟨-, hrt, hlv⟩
  · exact (h47 h0).elim
  -- `T` without the block: `eb`
  have hdisj := M.tempsDisj
  have hpos := M.tempsPos
  have hne : ∀ b ∈ eb, b ≠ (g 47, 16) := fun b hb he ↦ by
    subst he
    have hp := (List.pairwise_cons.1 hdisj.2).1 _ hb
    have := apart_self_pos hp
    omega
  have hT : tempsAfter ((g 47, 16) :: eb) [(g 47, 16)] [] = eb := by
    simp only [tempsAfter, List.append_nil, List.filter_cons, List.mem_singleton, not_true_eq_false,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    exact List.filter_eq_self.2 fun b hb ↦ by simpa using hne b hb
  have hla := M.on.rt.2.2.1
  have S2 := St_call (q := q) (old := [(g 47, 16)]) (new := []) H M hown hTb hA.kept hk1 hso1 hr1
    hr15' hrt (hkr hrt) (fun _ h ↦ h) hrsp2 hdf2 (fun p hp ↦ .inr ⟨_, List.mem_singleton_self _, hp⟩)
    (fun p hp _ ↦ ⟨⟨_, List.mem_singleton_self _, hp⟩, hTb _ hmemT p hp⟩)
    (fun b hb ↦ by rw [List.mem_singleton.1 hb]; exact hmemT)
    (fun b ↦ by
      rw [hlv, mem_erase_iff hla.2.1 (Nat.zero_lt_succ 15)]
      simp)
    (fun _ h ↦ by cases h) ⟨(fun _ h ↦ by cases h), List.Pairwise.nil⟩ hhkF
  rwa [hT] at S2

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
