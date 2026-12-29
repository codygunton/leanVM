module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Swap
public import ProverX64V3Clmul.Execute.WalkMem.CalleesIn
public import ProverX64V3Clmul.Execute.GrowOneCore
import ProverAsm.Heavy

/-!
# `Mem::grow` as a call on the `Mem` (x86-64)

`Mem::grow`'s contract on its page table and `used` (`Grow.GrowSpecIn`) gives `MemGrowSpecIn`, with
`Grow.growFrame` bytes more of stack: the page table's block is swapped for the grown one and the
new pages, which hold zeroes, the unwritten cells.

- `growPre`: `Grow.GrowPre` from a call on the `Mem`;
- `growPages`: the grown page table (`PagesAt`): the old pages' cells kept, the new ones unwritten;
- `memGrow_run`: its run (`SwapRun`) with the grown `Mem`, from `MemCallPre0`, each link at most
  `idx` (`Mem::link` grows to a cell it has already linked); `memGrow_spec0`: the call on the `Mem`;
- `memGrow_spec`: **`MemGrowSpecIn`**; `memGrow_of_contracts`: from the placed code.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Swap

open ProverX64V3Clmul.Runtime (SpecOrAbort)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem.E2.Callee
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt inRange_of_off wAgree0 CellAt.agree VecHdrAt.agree
  vec_elem_agree)
open ProverX64V3Clmul.Execute.SegRun (PagesAt CellAt cellAddr cellBytes pageCells)
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The `Mem`'s blocks but the page table's and the pages. -/
def tailRegs (h : MemHdrs) (x : Mem GPow) : List Region :=
  ProverAsm.Runtime.HashTable.block 32 h.ctrl h.t.mask ++ h.lv ++ h.rd.block 4 ++ h.gh.blocks x.g

/-- The pages after the growth: the `n` old ones, then the new pages `ps`. -/
def grownPg (pg : Nat → BitVec 64) (n : Nat) (ps : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  if i < n then pg i else ps.getD (i - n) 0

/-- The bytes of the `Mem` that `Mem::grow` writes: the page table's header and `used`. -/
def growW (ma p : BitVec 64) : Prop := InRange ma 24 p ∨ InRange (ma + 736#64) 8 p

end

public section

/-! ## The pages -/

theorem grownPg_old {pg : Nat → BitVec 64} {n : Nat} {ps : List (BitVec 64)} {i : Nat} (hi : i < n) :
    grownPg pg n ps i = pg i := by simp only [grownPg, hi, ↓reduceIte]

theorem grownPg_new {pg : Nat → BitVec 64} {n : Nat} {ps : List (BitVec 64)} {j : Nat}
    (hj : j < ps.length) : grownPg pg n ps (n + j) = ps[j] := by
  simp only [grownPg, show ¬ n + j < n by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  simp [List.getD, hj]

/-- The pages' regions after the growth: the old ones, then the new pages'. -/
theorem pageRegs_grown (pg : Nat → BitVec 64) (n : Nat) (ps : List (BitVec 64)) :
    pageRegs (grownPg pg n ps) (n + ps.length) = pageRegs pg n ++ ps.map (·, Grow.pageBytes) := by
  unfold pageRegs
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi ↦ ?_
    rw [grownPg_old (List.mem_range.1 hi)]
  · refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    have hi : i < ps.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    rw [grownPg_new hi]
    rfl

/-- **The `Mem`'s blocks after the growth**: the new page table's, the new pages, the others. -/
theorem blocks_grown (h : MemHdrs) (x : Mem GPow) (h' : VecHdr) (ps : List (BitVec 64)) (u : Nat) :
    (({ h with pt := h', pg := grownPg h.pg x.pages ps, rd := h.rd } : MemHdrs).blocks
      { x with pages := x.pages + ps.length, used := u }).Perm
      ((h'.block 8 ++ ps.map (·, Grow.pageBytes)) ++ (pageRegs h.pg x.pages ++ tailRegs h x)) := by
  refine List.perm_iff_count.2 fun a ↦ ?_
  simp only [MemHdrs.blocks, tailRegs, pageRegs_grown, List.count_append]
  omega

/-- The `Mem`'s blocks, the page table's first. -/
theorem blocks_pages (h : MemHdrs) (x : Mem GPow) :
    (h.blocks x).Perm (h.pt.block 8 ++ (pageRegs h.pg x.pages ++ tailRegs h x)) := by
  refine List.perm_iff_count.2 fun a ↦ ?_
  simp only [MemHdrs.blocks, tailRegs, List.count_append]
  omega

/-- **32 zero bytes are an unwritten cell.** -/
theorem cellAt_zero {d : DataMem} {a : BitVec 64}
    (h : ∀ i < 32, d.get? (a + BitVec.ofNat 64 i) = some 0) : CellAt d a Cell.unwritten := by
  have z : ∀ o n, o + n ≤ 32 → WordAt d (a + BitVec.ofNat 64 o) n 0 := fun o n hn ↦
    wordAt_of_digits (Nat.pow_pos (by decide)) fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (o + i) (by omega), Nat.zero_div]
      rfl
  have z0 : WordAt d a 8 0 := by
    have := z 0 8 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact ⟨z0, z 8 8 (by decide), z 16 8 (by decide), z 24 4 (by decide), z 28 1 (by decide)⟩

/-- **The page table after the growth**: its header `h'`, its entries the old pages, then the new
pages `ps`, zeroed; the old pages' cells kept, the others unwritten. -/
theorem growPages {d d' : DataMem} {ma : BitVec 64} {pt h' : VecHdr} {pg : Nat → BitVec 64}
    {n : Nat} {cells : Nat → Cell} {ps : List (BitVec 64)} (H : PagesAt d ma pt pg n cells)
    (hfresh : ∀ c, pageCells * n ≤ c → cells c = Cell.unwritten)
    (hhdr : ProverAsm.Statement.RawVec.RawVecAt d' ma h')
    (hlen : WordAt d' (ma + 16#64) 8 (n + ps.length)) (hle : n + ps.length ≤ h'.cap.toNat)
    (hold : BytesAt d' h'.ptr (NativeRustcX64.bytesOf d pt.ptr (8 * n)))
    (hnew : ∀ i (hi : i < ps.length),
      WordAt d' (h'.ptr + BitVec.ofNat 64 (8 * (n + i))) 8 ps[i].toNat ∧
        BytesAt d' ps[i] (List.replicate Grow.pageBytes 0))
    (hpages : ∀ i < n, AgreeAt d d' (pg i) pageBytes) :
    PagesAt d' ma h' (grownPg pg n ps) (n + ps.length) cells := by
  refine ⟨hhdr, hlen, hle, fun i hi ↦ ?_, fun c hc ↦ ?_⟩
  · by_cases h : i < n
    · rw [grownPg_old h]
      exact Grow.wordAt_of_copy hold (H.ptr i h) (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      have hj : j < ps.length := by omega
      rw [grownPg_new hj]
      exact (hnew j hj).1
  · have hmod := Nat.mod_lt c (show 0 < pageCells by decide)
    by_cases h : c < pageCells * n
    · have hpc : c / pageCells < n := by
        rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
        exact h
      have e : cellAddr (grownPg pg n ps) c = cellAddr pg c := by
        unfold cellAddr
        rw [grownPg_old hpc]
      rw [e]
      refine CellAt.agree (H.cell c h) ((hpages _ hpc).sub ?_)
      unfold pageBytes cellBytes at *
      omega
    · rw [hfresh c (Nat.le_of_not_lt h)]
      have hpc : c / pageCells < n + ps.length := by
        rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
        exact hc
      have hpn : n ≤ c / pageCells := by
        rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]
        exact Nat.le_of_not_lt h
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hpn
      have hjl : j < ps.length := by omega
      refine cellAt_zero fun i hi ↦ ?_
      have hlt : cellBytes * (c % pageCells) + i < Grow.pageBytes := by
        unfold cellBytes Grow.pageBytes
        unfold pageCells at hmod ⊢
        omega
      have hb := (hnew j hjl).2 (cellBytes * (c % pageCells) + i)
        (by rw [List.length_replicate]; exact hlt)
      rw [List.getElem_replicate] at hb
      unfold cellAddr
      rw [hj, grownPg_new hjl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hb

/-! ## The call -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {hm : MemHdrs} {x : Mem GPow}
  {tb : Option GPowHdr} {m : MachineData}

omit [Kraken.Labels] in
/-- The page table's block is one of the `Mem`'s. -/
private theorem mem_blocks_pt {hm : MemHdrs} {x : Mem GPow} {r : Region} (hr : r ∈ hm.pt.block 8) : r ∈ hm.blocks x := by
  simp [MemHdrs.blocks, hr]

/-- **`Mem::grow`'s precondition from a call on the `Mem`** at RDI, RSI a cell. -/
theorem growPre (P : MemCallPre0 rt (S + Grow.growFrame) σ (reg m .rdi) hm x tb m)
    (hidx : (reg m .rsi).toNat < 2 ^ 32) : Grow.GrowPre rt S σ hm.pt x.pages m := by
  have hnwM := P.noWrap
  have hle : Grow.memBytes ≤ memBytes := by decide
  have hnw : NoWrap (reg m .rdi) Grow.memBytes := by
    unfold NoWrap at hnwM ⊢
    omega
  have hsub : ∀ {p}, InRange (reg m .rdi) Grow.memBytes p → InRange (reg m .rdi) memBytes p :=
    fun hp ↦ lt_of_lt_of_le hp hle
  have hst : Apart (reg m .rdi) memBytes (rspOf m - BitVec.ofNat 64 (S + Grow.growFrame))
      (S + Grow.growFrame + 8) := P.stack _ List.mem_cons_self
  exact {
    rt := P.rt
    df := P.df
    mem := fun i hi ↦ P.mapped i (lt_of_lt_of_le hi hle)
    memNoWrap := hnw
    memStack := by
      unfold Apart at hst ⊢
      omega
    memOwn := fun p ⟨r, hr, hp⟩ ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact P.notOwned p ⟨_, List.mem_cons_self, hsub hp⟩
    memGot := fun l hl i hi hp ↦ P.got _ List.mem_cons_self l hl i hi (hsub hp)
    memLive := fun b hb hpos ↦ apart_of_bytes (P.rt.2.2.1.2.2 b hb).2.1 hnw hpos (by decide)
      fun p hp hpm ↦ P.liveOff b hb p hp (hsub hpm)
    hdr := P.full.mem.pages.hdr
    lenW := P.full.mem.pages.len
    le := P.full.mem.pages.le
    cap := P.full.ptCap
    live := fun b hb ↦ P.live b (mem_blocks_pt hb)
    blockStack := fun b hb ↦ P.stack b (List.mem_cons_of_mem _ (mem_blocks_pt hb))
    idx := lt_trans hidx (by decide) }

/-- **The run of `Mem::grow` on the `Mem`** (`SwapRun`), from its postcondition's facts. -/
theorem growRun (P : MemCallPre0 rt (S + Grow.growFrame) σ (reg m .rdi) hm x tb m) {m' : MachineData}
    {σ' : RtState} {h' : VecHdr} {ps : List (BitVec 64)}
    (hrt : RtPostRel rt (S + Grow.growFrame) σ σ' (fun p ↦ InRange (reg m .rdi) 24 p ∨
      InRange (reg m .rdi + 736#64) 8 p ∨ InRegions (hm.pt.block 8) p) (InRegions (hm.pt.block 8)) m m')
    (hiff : ∀ b, b ∈ σ'.live ↔ (b ∈ σ.live ∧ b ∉ hm.pt.block 8) ∨ b ∈ h'.block 8 ∨
      b ∈ ps.map (·, Grow.pageBytes))
    (hno : NotOwned σ' [(reg m .rdi, Grow.memBytes)]) (hdf : m'.df = false) (hnd : ps.Nodup)
    (hne : ∀ p ∈ ps, (p, Grow.pageBytes) ∉ h'.block 8)
    (hsrc : ∀ q, InRegions (h'.block 8 ++ ps.map (·, Grow.pageBytes)) q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (hm.pt.block 8) q) :
    SwapRun rt (S + Grow.growFrame) σ σ' (reg m .rdi) hm x (growW (reg m .rdi)) (hm.pt.block 8)
      (h'.block 8 ++ ps.map (·, Grow.pageBytes)) (pageRegs hm.pg x.pages ++ tailRegs hm x) m m' := by
  have hnwM := P.noWrap
  have hnw : NoWrap (reg m .rdi) Grow.memBytes := by
    unfold NoWrap memBytes at hnwM
    unfold NoWrap Grow.memBytes
    omega
  have hin : ∀ p, growW (reg m .rdi) p → InRange (reg m .rdi) Grow.memBytes p := fun p hp ↦
    hp.elim (fun hp ↦ lt_of_lt_of_le hp (by decide)) fun hp ↦
      inRange_of_off (o := 736) (k := 8) hnw (by decide) hp
  have hlb : ∀ {b}, b ∈ h'.block 8 → b ∈ σ'.live := fun hb ↦ (hiff _).2 (.inr (.inl hb))
  have hlp : ∀ {p}, p ∈ ps → (p, Grow.pageBytes) ∈ σ'.live := fun hp ↦
    (hiff _).2 (.inr (.inr (List.mem_map.2 ⟨_, hp, rfl⟩)))
  have hLD := hrt.2.2.1.2.1
  exact {
    df := hdf
    rt := rtPost_mono hrt (fun p hp ↦ or_assoc.2 hp) fun _ ↦ id
    wm := fun p hp ↦ lt_of_lt_of_le (hin p hp) (by decide)
    site := fun i hi hw ↦ by
      have hi' : i < memBytes := by unfold memBytes; omega
      rcases hw with hw | hw
      · refine struct_not_in (o := 0) (k := 24) hnwM hi' (by decide) (.inr (by omega)) ?_
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      · exact struct_not_in (o := 736) (k := 8) hnwM hi' (by decide) (by omega) hw
    wmOwn := fun p hp ↦ hno p ⟨_, List.mem_singleton_self _, hin p hp⟩
    perm := blocks_pages hm x
    swap := fun b ↦ by rw [hiff b, List.mem_append]
    src := hsrc
    pos := fun b hb ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · exact Grow.block_pos hb
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hb
        show 0 < Grow.pageBytes
        decide
    apart := by
      refine List.pairwise_append.2 ⟨Grow.block_pairwise, List.pairwise_map.2
        (List.Pairwise.imp_of_mem (fun ha hb hab ↦ Grow.apart_of_live hLD (hlp ha) (hlp hb)
          fun e ↦ hab (congrArg Prod.fst e)) hnd), fun b hb q hq ↦ ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact Grow.apart_of_live hLD (hlb hb) (hlp hp) fun e ↦ hne p hp (e ▸ hb) }

end

/-- The page table's length after `Mem::grow`: the model's pages. -/
theorem pagesTo_eq (n idx : Nat) : Grow.pagesTo n idx = max n (idx / 65536 + 1) := by
  unfold Grow.pagesTo
  split <;> omega

/-- `Mem.grow`, field by field. -/
theorem grow_eq (x : Mem GPow) (idx : Nat) :
    x.grow idx = { x with pages := Grow.pagesTo x.pages idx, used := idx + 1 } := by
  rw [pagesTo_eq]
  rfl

variable [Host] {rt : Runtime} {S : Nat}

/-- **`Mem::grow`'s run on the `Mem`, its links not bounded by `used`** (`SwapRun`), and the grown
`Mem` in memory: from `MemCallPre0`, each link at most `idx` (RSI). -/
theorem memGrow_run (hg : Grow.GrowSpecIn rt S) (σ : RtState) (hm : MemHdrs) (x : Mem GPow)
    (tb : Option GPowHdr) : SpecOrAbort (Kraken.label! memGrowLabel)
    (fun m ↦ MemCallPre0 rt (S + Grow.growFrame) σ (reg m .rdi) hm x tb m ∧
      (reg m .rsi).toNat < 2 ^ 32 ∧ ∀ c, ∀ p ∈ x.links c, p ≤ (reg m .rsi).toNat)
    (fun m m' ↦ ∃ σ' hm' old new keep, SwapRun rt (S + Grow.growFrame) σ σ' (reg m .rdi) hm x
        (growW (reg m .rdi)) old new keep m m' ∧
      MemFullAt m'.dmem (reg m .rdi) hm' (x.grow (reg m .rsi).toNat) ∧
      (hm'.blocks (x.grow (reg m .rsi).toNat)).Perm (new ++ keep) ∧ hm'.ctrl = hm.ctrl ∧
      hm'.t.mask = hm.t.mask) := by
  intro m ⟨P, hidx, hlk⟩
  have e : Kraken.label! memGrowLabel = Kraken.label! MemGrow.entryLabel := rfl
  rw [e]
  refine (hg σ hm.pt x.pages m (growPre P hidx)).mono fun st hs ↦
    hs.imp_left fun ⟨h1, h2, hQ⟩ ↦ ⟨h1, h2, ?_⟩
  obtain ⟨σ', h', ps, hrt, hused, hhdr, hlen, hlecap, hcap, -, hps, hold, hnew, hiff, -, hno, -, hdf,
    hnd, hne, hsrc, hal⟩ := hQ
  have hform : h'.ptr ≠ 0 ∧ h'.ptr.toNat % 8 = 0 := hal.elim (fun e ↦ e ▸ P.full.ptForm) fun e ↦ by
    have hL0 : 0 < Grow.pagesTo x.pages (reg m .rsi).toNat := by rw [pagesTo_eq]; omega
    have hbn : (h'.ptr, 8 * h'.cap.toNat) ∈ h'.block 8 := by
      have hc : h'.cap ≠ 0 := fun h0 ↦ by rw [h0] at hlecap; simp at hlecap; omega
      unfold VecHdr.block
      rw [ite_eq_right hc]
      exact List.mem_singleton_self _
    exact ⟨(hrt.2.2.1.2.2 _ ((hiff _).2 (.inr (.inl hbn)))).2.2.1, e⟩
  have R := growRun P hrt hiff hno hdf hnd hne hsrc
  have hnwM := P.noWrap
  -- The pages: the model's.
  have hL := pagesTo_eq x.pages (reg m .rsi).toNat
  have hLp : Grow.pagesTo x.pages (reg m .rsi).toNat = x.pages + ps.length := by omega
  rw [hLp] at hlen hlecap
  have hnot : ∀ i < memBytes, 24 ≤ i → (i < 736 ∨ 744 ≤ i) →
      ¬ growW (reg m .rdi) (reg m .rdi + BitVec.ofNat 64 i) := fun i hi h1 h2 hw ↦ by
    rcases hw with hw | hw
    · refine struct_not_in (o := 0) (k := 24) hnwM hi (by decide) (.inr (by omega)) ?_
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact struct_not_in (o := 736) (k := 8) hnwM hi (by decide) (by omega) hw
  have hK : ∀ {r}, r ∈ tailRegs hm x → AgreeAt m.dmem st.data.dmem r.1 r.2 := fun hr ↦
    R.keep_agree P (List.mem_append_right _ hr)
  have hpages : PagesAt st.data.dmem (reg m .rdi) h' (grownPg hm.pg x.pages ps)
      (x.pages + ps.length) x.cells :=
    growPages P.full.mem.pages P.full.fresh hhdr hlen hlecap hold
      (fun i hi ↦ ⟨(hnew i hi).1, (hnew i hi).2.2⟩) fun i hi ↦
        R.keep_agree P (r := (hm.pg i, pageBytes)) (List.mem_append_left _
          (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  have hreads : MemReadsAt st.data.dmem (reg m .rdi + 24#64) hm.rd x.unwrittenReads := by
    obtain ⟨hrd, hrde⟩ := P.full.reads
    refine ⟨VecHdrAt.agree hrd (R.struct_agree P (o := 24) (k := 24) (by decide) fun i h1 h2 ↦
      hnot i (by unfold memBytes; omega) h1 (.inl (by omega))), fun i hi ↦ wAgree0 (hrde i hi)
      (vec_elem_agree (fun r hr ↦ hK (by simp [tailRegs, hr])) hrd.2.2.2 hi) (by decide)⟩
  have hfull := P.full.regrow (fun h0 ↦ (P.emptyGroup h0).2.1)
    (fun i hi h1 h2 ↦ R.struct_same P hi (hnot i hi (by omega) h2))
    (fun r hr ↦ hK (by simp [tailRegs, hr])) (fun r hr ↦ hK (by simp [tailRegs, hr]))
    (fun r hr ↦ hK (by simp [tailRegs, hr])) (R.empty_agree P) hpages (Nat.le_add_right _ _) hcap hform
    hused (fun c p hp ↦ Nat.lt_succ_of_le (hlk c p hp)) (by unfold pageCells; omega) hreads
  rw [grow_eq, hLp]
  exact ⟨σ', _, _, _, _, R, hfull, blocks_grown hm x h' ps _, rfl, rfl⟩

/-- **`Mem::grow` as a call on the `Mem`, its links not bounded by `used`**: from `MemCallPre0`, each
link at most `idx` (RSI). -/
theorem memGrow_spec0 (hg : Grow.GrowSpecIn rt S) (σ : RtState) (hm : MemHdrs) (x : Mem GPow)
    (tb : Option GPowHdr) : SpecOrAbort (Kraken.label! memGrowLabel)
    (fun m ↦ MemCallPre0 rt (S + Grow.growFrame) σ (reg m .rdi) hm x tb m ∧
      (reg m .rsi).toNat < 2 ^ 32 ∧ ∀ c, ∀ p ∈ x.links c, p ≤ (reg m .rsi).toNat)
    (fun m m' ↦ MemCallPost rt (S + Grow.growFrame) σ (reg m .rdi) hm x tb
      (x.grow (reg m .rsi).toNat) (fun _ ↦ False) [] (fun _ _ ↦ True) m m') :=
  fun m hpre ↦ (memGrow_run hg σ hm x tb m hpre).mono fun _ hs ↦ hs.imp_left
    fun ⟨h1, h2, _, _, _, _, _, R, hfull, hperm, hctrl, hmask⟩ ↦
      ⟨h1, h2, MemCallPost.of_swap hpre.1 R hfull hperm hctrl hmask trivial⟩

/-- **`Mem::grow` as a call on the `Mem`**: `MemGrowSpecIn`, from its contract on its page table. -/
theorem memGrow_spec (hg : Grow.GrowSpecIn rt S) : MemGrowSpecIn rt (S + Grow.growFrame) :=
  fun σ hm x tb m ⟨P, hidx, hle⟩ ↦ memGrow_spec0 hg σ hm x tb m
    ⟨P.pre0, hidx, fun c p hp ↦ le_trans (Nat.le_of_lt (P.held.full.linksLt c p hp)) hle⟩

/-- **`Mem::grow` as a call on the `Mem`**, from its placed code and the allocator's contracts. -/
theorem memGrow_of_contracts {k kg kf Sr : Nat} (hp : Placed ProverX64V3Clmul.Execute.MemGrow.code k)
    (hpg : Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hcalloc : CallocSpec rt S) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : MemGrowSpecIn rt (S + Grow.growFrame) :=
  memGrow_spec (GrowOne.grow_spec_alloc hp hpg hpf hcalloc hmal hre hS)

#guard_axioms memGrow_spec0
#guard_axioms memGrow_spec
#guard_axioms memGrow_of_contracts

end

end ProverX64V3Clmul.Execute.WalkMem.Swap
