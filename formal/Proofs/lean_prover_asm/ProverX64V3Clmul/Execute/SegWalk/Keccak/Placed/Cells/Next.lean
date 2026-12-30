module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Words
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: a call of `next`

`next_call`: from a cut `A` of the cells' walk, the placed write's state with the temporary blocks
`T`, a call leaf of `next` (`Callee.ShuntNextSpec`) with the iterator at `o(%rsp)` (`start = j`,
`end = n`), to the cut `B` after it with `NextOut`: the range done, a cell `base + j` in range, or
past `MAX_CELLS` with the residual the error, its blocks added to `T`; or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (wordOf_add)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.WalkMem.Callee (ShuntNextPost shuntNextLabel)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- A word's low `u32`. -/
abbrev u32v (x : BitVec 64) : Nat := (x.setWidth 32).toNat

/-- The residual's `Ok` niche. -/
abbrev ones : BitVec 64 := BitVec.ofNat 64 18446744073709551615

/-- **`next`'s result at its return** at `d`, the ghosts `g` (EAX `44`, EDX `45`, the residual's
first word `46`, `start`/`end` `48`), the iterator from `start = j` to `end = n`, the temporary
blocks `T` before: the range done; a cell `base + j` below `MAX_CELLS`; or past it, the residual
at `528` the error of `OutOfMemory` (tag `6` at `552`), its blocks `eb` added to `T`. -/
def NextOut [Kraken.Labels] (q : PC) (T : List Region) (j n : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  (n ≤ j ∧ u32v (g 44) = 0 ∧ g 46 = ones ∧ g 48 = BitVec.ofNat 64 (j + 256 ^ 4 * n) ∧
      q.St T d) ∨
    (j < n ∧ q.base + j < 2 ^ 28 ∧ u32v (g 44) = 1 ∧ u32v (g 45) = q.base + j ∧ g 46 = ones ∧
      g 48 = BitVec.ofNat 64 (j + 1 + 256 ^ 4 * n) ∧ q.St T d) ∨
    (j < n ∧ 2 ^ 28 ≤ q.base + j ∧ u32v (g 44) = 0 ∧ ∃ eb f,
      NewErrAt d.dmem (q.r.c.R + 528#64) f q.r.c.pc eb ∧
      WordAt d.dmem (q.r.c.R + 552#64) 4 6 ∧ q.St (T ++ eb) d)

end

public section

/-- Two four-byte words make an eight-byte one. -/
theorem wordAt_join {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : WordAt d a 4 x)
    (hy : WordAt d (a + 4#64) 4 y) : WordAt d a 8 (x + 256 ^ 4 * y) := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · by_cases h : i < 4
    · exact hx.1 i h
    · have := hy.1 (i - 4) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 + (i - 4) = i by omega] at this
  · rw [show (8 : Nat) = 4 + 4 from rfl, wordOf_add, hx.2, hy.2]

theorem inLim_of_mem [Kraken.Labels] {env : Env} {x : Nat × Nat × Nat}
    {l : List (Nat × Nat × Nat)} (hx : x ∈ l) {a : BitVec 64} (h : InLim env [x] a) :
    InLim env l a := by
  obtain ⟨y, hy, rest⟩ := h
  rw [List.mem_singleton.1 hy] at rest
  exact ⟨x, hx, rest⟩

theorem tempsAfter_nil (T new : List Region) : tempsAfter T [] new = T ++ new := by
  simp [tempsAfter]

variable [Host] {ρ : RunCfg} {k : Nat} {q : PC}

/-- **A frame byte off a call's gift** is kept by the call. -/
theorem frame_keep_call {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr}
    {ks : Array LeanVM.Semantics.KeccakState} {lanes : LeanVM.Semantics.KeccakState}
    {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow} {tb1 : Option GPowHdr} {T : List Region}
    {d : MachineData} (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T d) {st1 : MachineData}
    (hk1 : Kept d.dmem st1.dmem) (hr1 : rspOf st1 = c.R - 8#64) {σ2 : RtState}
    {G Gr : BitVec 64 → Prop} {st2 : MachineData} (hrt : RtPostRel c.rt c.S σ1 σ2 G Gr st1 st2)
    {p : BitVec 64} (hF : InRange (frameReg c.R).1 (frameReg c.R).2 p) (hG : ¬ G p) :
    st2.dmem.get? p = st1.dmem.get? p :=
  hrt.2.2.2.1 p (by
    rintro (h | h | h | h)
    · exact M.frame.notOwned p ⟨_, List.mem_singleton_self _, hF⟩ h
    · exact frame_scratch_false M hr1 hF h
    · exact hG h
    · exact not_isNone_of_isSome (hk1 _ (mapped_byte M.frame.mapped hF)) h)

/-- **A call of `next`** (see the module's docstring). -/
theorem next_call (hp : KOn ρ k q.r.c q.la) (H : OpPre q.r.c)
    (hR : ReadsOff q.r.c.toHCtx ((q.la, 24) :: rowBlocks q.r.c.rs ++ q.hk.block lanesBytes)) (hrm : SegWalk.Room ρ q.r.s 1 1)
    (C : ShuntNextE ρ q.r.c.rt q.r.c.S) (P : q.r.Loc) {A B : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = rs0 ++ (28, 8) :: more) (hr15A : A.S.reg .r15 = some (.var 15))
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k A Q g st) (h28 : g 28 = gotAddr "free") {T : List Region}
    (hmore : ∀ p ∈ more, (g p.1, p.2) ∈ T)
    (h4 : ∀ b n, (A.envAt k g st.data).regions[4]? = some (b, n) → (b, n) ∈ T ∧ n = 16)
    (S0 : q.St T st.data) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call shuntNextLabel i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {resM lim : List (Nat × Nat × Nat)} {o : Nat}
    {pre : List (Reg64 × Sym)} {pw : List Write}
    (hck : callChk σ resN resM A B B.rs.length S lim (climN o) pre pw = true)
    (hlim : ∀ x ∈ lim, x ∈ limB) (hr15S : S.reg .r15 = some (.var 15))
    (hclim : ∀ x ∈ climN o, x.1 = 0 ∧ fwOk x = true) (hal : B.aliases = [])
    (hf44 : resN.find? (fun x ↦ x.2 == 44) = some (.rax, 44))
    (hf45 : resN.find? (fun x ↦ x.2 == 45) = some (.rdx, 45))
    (hf46 : resM.find? (fun x ↦ x.2.2 == 46) = some (0, 536, 46))
    (hf48 : resM.find? (fun x ↦ x.2.2 == 48) = some (0, o + 24, 48))
    (ho : 1856 ≤ o) (ho2 : o + 32 ≤ 2800)
    (hrdi : reg st1.data .rdi = q.r.c.R + BitVec.ofNat 64 o) {j n : Nat}
    (hw0 : WordAt st1.data.dmem (q.r.c.R + BitVec.ofNat 64 o) 8 (q.r.c.R + 128#64).toNat)
    (hw8 : WordAt st1.data.dmem (q.r.c.R + BitVec.ofNat 64 o + 8#64) 8 (q.r.c.R + 1396#64).toNat)
    (hwj : WordAt st1.data.dmem (q.r.c.R + BitVec.ofNat 64 o + 16#64) 4 j)
    (hwn : WordAt st1.data.dmem (q.r.c.R + BitVec.ofNat 64 o + 20#64) 4 n)
    (hw24 : WordAt st1.data.dmem (q.r.c.R + BitVec.ofNat 64 o + 24#64) 8
      (q.r.c.R + 528#64).toNat)
    (hbase : WordAt st1.data.dmem (q.r.c.R + 1396#64) 4 q.base)
    (hres : WordAt st1.data.dmem (q.r.c.R + 528#64) 8 (2 ^ 64 - 1))
    {Q' : (Nat → BitVec 64) → MachineData → Prop}
    (hQ' : ∀ (st2 : MachineState),
      NextOut q T j n (gC σ resN resM (A.envAt k g st.data) st2.data) st2.data →
      Q' (gC σ resN resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually ρ.tr (fun st2 ↦
      q.r.At k B Q' (gC σ resN resM (A.envAt k g st.data) st2.data) st2 ∨ ρ.Stp st2) st1 := by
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
  have hU := M.under hp hR hrm
  set E := A.envAt k g st.data with hE
  have hreg := RC.regions_gh (k := k) hrs hg (d := st.data)
  rw [List.map_cons, h28] at hreg
  have hb0 : E.base 0 = q.r.c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have h0 : E.regions[0]? = some (q.r.c.R - 8#64, 2808) := by rw [hreg]; rfl
  have hr16 : reg st1.data .rdi + 16#64 = q.r.c.R + BitVec.ofNat 64 (o + 16) := by
    rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
  -- the call's gift is in its ranges `climN o`, the handler's frame writes
  have hGlim : ∀ a, (InRange (reg st1.data .rdi + 16#64) 4 a ∨
      InRange (q.r.c.R + 528#64) errBytes a) → InLim E (climN o) a := by
    rintro a (ha | ha)
    · rw [hr16] at ha
      exact inLim_of_mem (List.mem_cons_self) (by
        have := inLim_frame P h0 (x := o + 16) (n := 4) (by omega) (by decide) ha
        rwa [show o + 16 + 8 = o + 24 by omega, show o + 24 + 4 = o + 28 by omega] at this)
    · exact inLim_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
        (inLim_frame P h0 (x := 528) (n := 104) (by decide) (by decide) ha)
  have hGfw : ∀ a, InLim E (climN o) a → (InRange (frameReg q.r.c.R).1 (frameReg q.r.c.R).2 a ∧
      fw q.r.c a ∧ ¬ rowsArea q.r.c.R a) := by
    rintro a ⟨x, hx, b, sz, hb, hb1, hb2⟩
    obtain ⟨hx0, hok⟩ := hclim x hx
    rw [hx0, h0] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact fw_of_fwOk H hok hb1 hb2
  have hmore' : ∀ b ∈ more.map (fun p ↦ (g p.1, p.2)), b ∈ T := fun b hb ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    exact hmore p hp
  have hspec := specOrStop_rsp (C σ1 (q.r.c.R + 128#64) (q.r.c.R + 1396#64) (q.r.c.R + 528#64)
    (BitVec.ofNat 64 q.r.c.prog) q.r.c.pc q.base j n)
  have hPc := shunt_pre (T := T) H hR M hk1 hso1 hr1 SC ho ho2 hrdi (by rw [hrdi]; exact hw0)
    (by rw [hrdi]; exact hw8) (by rw [hrdi]; exact hwj) (by rw [hrdi]; exact hwn)
    (by rw [hrdi]; exact hw24) hbase hres
  have hfr : ∀ {x n : Nat}, 0 < n → x + n ≤ 2800 → Owns ρ (InRange (q.r.c.R + BitVec.ofNat 64 x) n) := fun hn hx ↦ hp.frame_range H hx hn
  have hsub : ∀ a, sitesFoot st1.data.dmem (BitVec.ofNat 64 q.r.c.prog) a → sitesFoot q.r.c.m0.dmem (BitVec.ofNat 64 q.r.c.prog) a := fun a ha ↦
    ((errReadsT H hR M hr1 (fun p hw hT ↦ hso1 p fun h ↦ h.elim (fun h ↦ hw (.inr h.1)) hT)).2.2.2 a ha).2
  have hIn : ShuntIn ρ σ1 q.r.c.S (q.r.c.R + 128#64) (q.r.c.R + 1396#64) (q.r.c.R + 528#64) (BitVec.ofNat 64 q.r.c.prog) st1.data :=
    { stk := hp.hin.onStk hr1
      iter := by rw [hrdi]; exact hfr (by decide) (by omega)
      resOwn := hfr (x := 528) (n := 104) (by decide) (by decide)
      env := fun d a ha ↦ (hfr (x := 128) (n := 12) (by decide) (by decide) d a ha).1
      bp := fun d a ha ↦ (hfr (x := 1396) (n := 4) (by decide) (by decide) d a ha).1
      sites := fun d a ha ↦ hp.hin.sites _ (fun _ _ ↦ rfl) d a (hsub a ha)
      consts := hp.hin.errConsts
      thaw := hU.hin.thaw_off SC.toSegOn rfl fun a ha hf ↦ foot_not_frame SC.held M.frame hf (hGfw a (hGlim a ha)).1 }
  refine callRtM P hrs hA hm hpc hi hck hspec ⟨hPc, hIn, (hp.hin.short _ fun _ _ ↦ rfl).mono hsub⟩ (fun m2 hq ↦ ?_) fun st2 hq ↦ ?_
  · obtain ⟨⟨⟨hdf2, σ2, eb, hrt, -⟩, -⟩, -⟩ := hq
    exact ⟨hdf2, ⟨hrt.1.1, hU.hin.kept hU.full SC.rt hrt⟩, chg_rt M hown hA.kept hk1 hr1 hrt hreg hmore' (fun a ha ↦ hGlim a ha)⟩
  refine ⟨fresh2_none le_rfl, (fun x hx ↦ by rw [hal] at hx; cases hx), hQ' st2 ?_⟩
  obtain ⟨⟨⟨hdf2, σ2, eb, hrt, hno, hls, hha, hcase⟩, hhkN⟩, hrsp2⟩ := hq
  -- the blocks handed out: none or the error's
  have hpos : ∀ b ∈ eb, 0 < b.2 := by
    rcases hcase with ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, f, hne, -⟩
    · simp
    · simp
    · obtain ⟨cap, ptr, -, -, -, hcp, -⟩ := hne
      rcases hcp with ⟨-, rfl⟩ | ⟨hc, rfl⟩
      · simp
      · simp only [List.mem_singleton]; rintro b rfl; dsimp only; omega
  have hle1 : eb.length ≤ 1 := by
    rcases hcase with ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, f, hne, -⟩
    · simp
    · simp
    · obtain ⟨cap, ptr, -, -, -, hcp, -⟩ := hne
      rcases hcp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have hnd : Disjoint eb := by
    refine ⟨fun b hb ↦ (hha b hb).2.1, ?_⟩
    match eb, hle1 with
    | [], _ => exact List.Pairwise.nil
    | [_], _ => exact List.pairwise_singleton _ _
  have S2 := St_call (q := q) (old := []) (new := eb) H M hown hTb hA.kept hk1 hso1 hr1 hr15'
    hrt (hU.hin.kept hU.full SC.rt hrt) (fun _ h ↦ h.elim) hrsp2 hdf2 (fun p hp ↦ .inl (hGfw p (hGlim p hp)))
    (fun p hp ho ↦ (hno p (hp.elim (fun h ↦ ⟨_, List.mem_cons_self, h⟩)
      fun h ↦ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩) ho).elim)
    (fun _ h ↦ by cases h) (by simpa using hls) (fun b hb ↦ ⟨hha b hb, hpos b hb⟩) hnd hhkN
  rw [tempsAfter_nil] at S2
  -- the ghosts after the call
  have g44 : u32v (gC σ resN resM E st2.data 44) = u32Arg st2.data .rax := by
    simp only [gC, hf44]; rfl
  have g45 : u32v (gC σ resN resM E st2.data 45) = u32Arg st2.data .rdx := by
    simp only [gC, hf45]; rfl
  have hn46 : resN.find? (fun x ↦ x.2 == 46) = none := rfl
  have hn48 : resN.find? (fun x ↦ x.2 == 48) = none := rfl
  have g46 : gC σ resN resM E st2.data 46 = word st2.data.dmem (q.r.c.R + 528#64) := by
    simp only [gC, hn46, hf46]
    rw [hb0, FrameAddress.sub8_add _ _ (by omega)]
  have g48 : gC σ resN resM E st2.data 48 =
      word st2.data.dmem (q.r.c.R + BitVec.ofNat 64 o + 16#64) := by
    simp only [gC, hn48, hf48]
    rw [hb0, FrameAddress.sub8_add _ _ (by omega), show o + 24 - 8 = o + 16 by omega,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  -- `end` kept by the call
  have hwn2 : WordAt st2.data.dmem (q.r.c.R + BitVec.ofNat 64 o + 16#64 + 4#64) 4 n := by
    have e20 : q.r.c.R + BitVec.ofNat 64 o + 16#64 + 4#64 =
        q.r.c.R + BitVec.ofNat 64 (o + 20) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have e20' : q.r.c.R + BitVec.ofNat 64 o + 20#64 = q.r.c.R + BitVec.ofNat 64 (o + 20) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e20]
    rw [e20'] at hwn
    obtain ⟨⟨-, nw20, -⟩, e20n, in20⟩ := frame_outOk H M hk1 hr1 (x := o + 20) (n := 4)
      (by decide) (by omega)
    obtain ⟨⟨-, nw16, -⟩, e16n, -⟩ := frame_outOk H M hk1 hr1 (x := o + 16) (n := 4)
      (by decide) (by omega)
    obtain ⟨⟨-, nw528, -⟩, e528, -⟩ := frame_outOk H M hk1 hr1 (x := 528) (n := errBytes)
      (by decide) (by decide)
    have hE : errBytes = 104 := rfl
    refine hwn.of_agree fun x hx ↦ frame_keep_call M hk1 hr1 hrt (in20 _ (inRange_off0 hx)) ?_
    have hb := (ProverX64V3Clmul.Runtime.inRange_iff nw20).1 (inRange_off0 hx)
    rw [e20n] at hb
    rintro (h | h)
    · rw [hr16] at h
      have h' := (ProverX64V3Clmul.Runtime.inRange_iff nw16).1 h
      rw [e16n] at h'
      omega
    · have h' := (ProverX64V3Clmul.Runtime.inRange_iff nw528).1 h
      rw [e528] at h'
      omega
  rcases hcase with ⟨hle, rfl, hax, hwj2, hres2⟩ | ⟨hlt, hb28, rfl, hax, hdx, hwj2, hres2⟩ |
    ⟨hlt, hge, hax, hwj2, f, hne, htag⟩
  · rw [List.append_nil] at S2
    refine .inl ⟨hle, by rw [g44]; exact hax, by rw [g46, FrameAddress.word_of_wordAt hres2]; rfl,
      ?_, S2⟩
    rw [hrdi] at hwj2
    rw [g48, FrameAddress.word_of_wordAt (wordAt_join hwj2 hwn2)]
  · rw [List.append_nil] at S2
    refine .inr (.inl ⟨hlt, hb28, by rw [g44]; exact hax, by rw [g45]; exact hdx,
      by rw [g46, FrameAddress.word_of_wordAt hres2]; rfl, ?_, S2⟩)
    rw [hrdi] at hwj2
    rw [g48, FrameAddress.word_of_wordAt (wordAt_join hwj2 hwn2)]
  · refine .inr (.inr ⟨hlt, hge, by rw [g44]; exact hax, eb, f, hne, ?_, S2⟩)
    rwa [BitVec.add_assoc, show (528#64 : BitVec 64) + 24#64 = 552#64 from rfl] at htag

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
