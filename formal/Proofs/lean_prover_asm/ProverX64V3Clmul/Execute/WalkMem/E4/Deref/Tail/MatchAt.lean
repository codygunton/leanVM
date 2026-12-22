module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Push

/-!
# A handler's walk where the loop's state does not hold (x86-64)

Between a call into the runtime and the end of a push into a new chunk, the machine is not at the
loop's state (`On`): the runtime's state and the rows' blocks change. A walk's `Match` there needs
only the frame: RSP `R`, the fixed regions mapped, the fixed locals' words (`FrameAt`), and the
fixed regions' layout, which `On` at an earlier machine gives.

- `FrameAt.of_on`, `FrameAt.of_kept`: at the loop's state; and carried to a machine that kept the
  mapped bytes and the frame above `R` off the `Drow` table's 32 bytes (`FrameKept`).
- `On.env_wf_mapped`, `FrameAt.handler_match`: `On.env_wf` and `On.handler_match` from them.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.WalkMem.E3

@[expose] public section

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m x y : MachineData}

/-- **The frame a walk reads**: RSP `R`, the fixed regions mapped, the fixed locals' words. -/
structure FrameAt (c : Ctx) (s : LS) (L : Nat) (x : MachineData) : Prop where
  rsp : rspOf x = c.R
  mapped : ∀ r ∈ c.fixedRegs, Mapped x.dmem r.1 r.2
  slots : ∀ w ∈ slotWords c s L, WordAt x.dmem (c.slot w.1) w.2.1 w.2.2

/-- The `Drow` table's 32 bytes in the `RowSet` (`1584(%rsp)`). -/
abbrev tbl3 (c : Ctx) : BitVec 64 := c.slot 1584

/-- **The frame above `R` kept** from `x` to `y`, off the `Drow` table's 32 bytes. -/
def FrameKept (c : Ctx) (x y : MachineData) : Prop :=
  ∀ p, InRange c.R walkFrame p → ¬ InRange (tbl3 c) 32 p → y.dmem.get? p = x.dmem.get? p

omit [Host] in
theorem FrameKept.refl (c : Ctx) (x : MachineData) : FrameKept c x x := fun _ _ _ ↦ rfl

omit [Host] in
theorem FrameKept.trans {z : MachineData} (h1 : FrameKept c x y) (h2 : FrameKept c y z) :
    FrameKept c x z := fun p hp ht ↦ (h2 p hp ht).trans (h1 p hp ht)

theorem FrameAt.of_on (h : On c s L m) : FrameAt c s L m :=
  ⟨h.rsp, h.held.mapped, fun _ hw ↦ h.slot hw⟩

omit [Host] in
/-- The `Drow` table's bytes are the `RowSet`'s. -/
theorem tbl3_rows {p : BitVec 64} (hp : InRange (tbl3 c) 32 p) : InRange c.rows 192 p := by
  have e : tbl3 c = c.rows + BitVec.ofNat 64 96 := by
    simp only [tbl3, Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl
  rw [e] at hp
  exact Hints.inRange_sub (o := 96) (by decide) hp

/-- **The frame carried**: from the loop's state at `m`, a machine at RSP `R` that kept the mapped
bytes and the frame above `R` off the `Drow` table. -/
theorem FrameAt.of_kept (h : On c s L m) (hrsp : rspOf y = c.R) (hk : Kept m.dmem y.dmem)
    (hf : FrameKept c m y) : FrameAt c s L y := by
  have hnw := h.frame_noWrap
  refine ⟨hrsp, fun r hr i hi ↦ hk _ (h.held.mapped r hr i hi), fun w hw ↦ ?_⟩
  refine (h.slot hw).of_agree fun i hi ↦ ?_
  have hs : slotBytes c (c.slot w.1 + BitVec.ofNat 64 i) :=
    .inl ⟨_, slotWords_offs w hw, Hints.inRange_off0 hi⟩
  exact hf _ (local_above (hl := false) hnw (.inl hs))
    fun ht ↦ (h.held.rowW_off (.inl (tbl3_rows ht))).2.2.2.2.2.2.2.1 hs

/-- **`On.env_wf` at another machine** with the fixed regions mapped. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.env_wf_mapped (h : On c s L m)
    (hmap : ∀ r ∈ c.fixedRegs, Mapped y.dmem r.1 r.2) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64}
    (hex : ∀ e ∈ ex, Mapped y.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    (hfix : ∀ e ∈ ex, ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2)
    (hpair : ∀ j j' e e', j ≠ j' → (5 + j ∉ ro ∨ 5 + j' ∉ ro) → ex[j]? = some e →
      ex[j']? = some e' → Apart e.1 e.2 e'.1 e'.2) :
    (c.env y ex ro ret).WFRo := by
  have hlen : c.fixedRegs.length = 5 := rfl
  refine Env.wf_of_ro (allOf_forall fun e he ↦ ?_) fun r r' b b' n n' hro hne hb hb' ↦ ?_
  · change e ∈ c.fixedRegs ++ ex at he
    rcases List.mem_append.mp he with he | he
    · exact ⟨hmap e he, h.fixed_noWrap he⟩
    · exact hex e he
  · change (c.fixedRegs ++ ex)[r]? = some (b, n) at hb
    change (c.fixedRegs ++ ex)[r']? = some (b', n') at hb'
    by_cases hr : r < 5 <;> by_cases hr' : r' < 5
    · rw [List.getElem?_append_left (by omega)] at hb hb'
      exact h.fixed_apart hne hb hb'
    · rw [List.getElem?_append_left (by omega)] at hb
      rw [List.getElem?_append_right (by omega)] at hb'
      exact (hfix _ (List.mem_of_getElem? hb') _ (List.mem_of_getElem? hb)).symm
    · rw [List.getElem?_append_right (by omega)] at hb
      rw [List.getElem?_append_left (by omega)] at hb'
      exact hfix _ (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hb')
    · rw [List.getElem?_append_right (by omega)] at hb hb'
      rw [hlen] at hb hb'
      exact hpair (r - 5) (r' - 5) _ _ (by omega)
        (.inl (by rw [show 5 + (r - 5) = r by omega]; exact hro)) hb hb'

omit [Host] in
/-- **`On.handler_match` from the frame alone.** -/
theorem FrameAt.handler_match [Kraken.Labels] (h : FrameAt c s L m)
    {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {regs : List (Reg64 × Sym)} {ws : List Write} {al : List (Sym × Nat × Int)}
    {labs : List (Label × Nat)} {bd : List (Sym × Nat)}
    (hlabs : ∀ l ∈ labs, (c.env m ex ro ret).base l.2 = (Kraken.label! l.1).toBitVec)
    (hbd : ∀ q ∈ bd, (q.1.eval (c.env m ex ro ret)).toNat < q.2)
    (hregs : ∀ p ∈ regs, m.regs.get64 p.1 = p.2.eval (c.env m ex ro ret))
    (hws : ∀ w ∈ ws, ∀ i < w.n,
      m.dmem.get? ((c.env m ex ro ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c.env m ex ro ret)) i))
    (hal : ∀ p ∈ al, p.1.eval (c.env m ex ro ret) =
      (c.env m ex ro ret).base p.2.1 + BitVec.ofInt 64 p.2.2) :
    Match (c.env m ex ro ret) (handlerS (ex.map (·.2)) ro regs ws al labs bd) m := by
  have hb : ∀ {j : Nat} {r : Region}, c.fixedRegs[j]? = some r → (c.env m ex ro ret).base j = r.1 :=
    fun hj ↦ Env.base_eq (c.env_base_fixed m ex ro ret hj)
  have hp : ∀ {j : Nat} {r : Region}, c.fixedRegs[j]? = some r → ∀ n : Nat,
      (Sym.ptr j (n : Int)).eval (c.env m ex ro ret) = r.1 + BitVec.ofNat 64 n :=
    fun hj n ↦ eval_ptr (c.env_base_fixed m ex ro ret hj) n
  have hregs' : AllOf (fun p : Reg64 × Sym ↦ m.regs.get64 p.1 = p.2.eval (c.env m ex ro ret))
      ((.rsp, .ptr 0 8) :: regs) := by
    refine ⟨?_, allOf_forall hregs⟩
    show rspOf m = Sym.eval _ (Sym.ptr 0 ((8 : Nat) : Int))
    rw [hp c.fixedRegs_frame 8, h.rsp]
    exact (BitVec.sub_add_cancel _ _).symm
  refine { match_ofMachine_ro (ro := ro) (sregions := fixedSizes ++ ex.map (·.2)) (labels := labs)
      (bounds := bd) ?_ hregs' (allOf_forall hlabs) (allOf_forall hbd) (allOf_forall hal) with known := ?_ }
  · show RegionsOk ((c.fixedRegs ++ ex).map (·.2)) (c.fixedRegs ++ ex)
    exact regionsOk_snd _
  · intro w hw i hi
    rcases List.mem_append.mp hw with hw | hw
    · have hs : ∀ {o v : Nat} {x : BitVec 64}, (o, 8, v) ∈ slotWords c s L → x.toNat = v →
          ∀ i < 8, m.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i) :=
        fun hw hx i hi ↦ slot_byte (h.slots _ hw) hx hi
      have hw0 : (c.env m ex ro ret).base 0 = c.R - 8#64 := hb c.fixedRegs_frame
      have hv : ∀ {j : Nat} {r : Region} (o : Int), c.fixedRegs[j]? = some r →
          ((Sym.ptr j o).eval (c.env m ex ro ret)).toNat = (r.1 + BitVec.ofInt 64 o).toNat :=
        fun o hj ↦ by
          show ((c.env m ex ro ret).base _ + BitVec.ofInt 64 o).toNat = _
          rw [hb hj]
      simp only [loopWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only at hi ⊢ <;> rw [hw0]
      · exact hs (o := 8) (v := c.ma.toNat) (by simp [slotWords]) ((hv 0 rfl).trans (by simp)) i hi
      · exact hs (o := 24) (v := c.res.toNat) (by simp [slotWords]) ((hv 0 rfl).trans (by simp)) i hi
      · exact hs (o := 704) (v := (c.ma + 48#64).toNat) (by simp [slotWords]) ((hv 48 rfl).trans rfl) i hi
      · exact hs (o := 1224) (v := (c.ma + 24#64).toNat) (by simp [slotWords]) ((hv 24 rfl).trans rfl) i hi
      · exact hs (o := 1360) (v := (c.ma + 72#64).toNat) (by simp [slotWords]) ((hv 72 rfl).trans rfl) i hi
      · exact hs (o := 984) (v := c.ra.toNat) (by simp [slotWords]) ((hv 0 rfl).trans (by simp)) i hi
      · exact hs (o := 2096) (v := (c.ra + 48#64).toNat) (by simp [slotWords]) ((hv 48 rfl).trans rfl) i hi
      · exact hs (o := 1424) (v := c.la.toNat) (by simp [slotWords]) ((hv 0 rfl).trans (by simp)) i hi
      · exact hs (o := 1384) (v := 2 ^ 64 - 1) (by simp [slotWords])
          (by rw [Sym.eval, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by norm_num)) i hi
      · exact hs (o := 2088) (v := 2 ^ 60 - 1) (by simp [slotWords])
          (by rw [Sym.eval, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by norm_num)) i hi
    · exact hws w hw i hi

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
