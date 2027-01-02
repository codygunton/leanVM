module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Walk91

/-!
# `run_group`'s cofactor loop between the walks (x86-64)

`cof_step`: from `b91` at the template `T91 half`, the machine reaches `b92` at `T92 half`: the
loop's inputs (`CofIn`) read off the template, `cof_loop` run, and the template after it checked
word by word: the cofactors (`cofWords`) are the model's cofactors (`cofVal`) of the group's packs
`eV` and the row's weights `wV`, everything else as before the loop.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Runtime (WordAt)

@[expose] public section

/-- The group's packs as the variables give them: `e x q`, the block's word at
`16640 + 512 half + 1024 x + 32 q + 8 j`. -/
def eV (half : Nat) (V : Nat → BitVec 64) (x q : Nat) : Ymm :=
  fun j ↦ V (boxVar (16640 + 512 * half + 1024 * x + 32 * q + 8 * j))

/-- The row's weights as the variables give them: word `k` of weight `x`, from the frame. -/
def wV (V : Nat → BitVec 64) (x k : Nat) : Ymm := fun j ↦ V (stackVar (wStackOff x k + 8 * j))

end

public section

section
variable [Kraken.Labels] {V : Nat → BitVec 64} {m : MachineData}

theorem lay_base0 : (lay.env m V).base 0 = reg m .rsp := rfl
theorem lay_base1 : (lay.env m V).base 1 = reg m .r15 := rfl
theorem lay_vars : (lay.env m V).vars = V := rfl

/-- `run_group` reads and writes its frame and its box, and reads the jump tables. -/
theorem lay_rgIn {Rd Wr : BitVec 64 → Prop} {F box : BitVec 64} (hF : reg m .rsp = F) (hb : reg m .r15 = box)
    (hC : ∀ p, InRange F 6304 p ∨ InRange box 30112 p → Rd p ∧ Wr p) (hR : ∀ p, InRange (Kraken.label! jt0).toBitVec 16 p ∨ InRange (Kraken.label! jt1).toBitVec 16 p → Rd p) : RgIn Rd Wr lay V m := by
  intro r b n hr i hi
  have h4 : r < 4 := (List.getElem?_eq_some_iff.mp hr).1
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
  · have := hC (reg m .rsp + BitVec.ofNat 64 i) (.inl (by rw [hF]; exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
    exact ⟨this.1, fun _ ↦ this.2⟩
  · have := hC (reg m .r15 + BitVec.ofNat 64 i) (.inr (by rw [hb]; exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (Nat.lt_of_lt_of_le hi (by decide))))
    exact ⟨this.1, fun _ ↦ this.2⟩
  · exact ⟨hR _ (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)), fun h ↦ absurd (by decide) h⟩
  · exact ⟨hR _ (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)), fun h ↦ absurd (by decide) h⟩

/-- A word of eight bytes of a template, as a `WordAt`. -/
theorem AtCut.wordAt {L : Layout} {T : CutT} (h : AtCut L T V m) {r off : Nat} {s : Sym}
    (hw : (⟨r, off, 8, s⟩ : Write) ∈ T.words) :
    WordAt m.dmem ((L.env m V).base r + BitVec.ofNat 64 off) 8 (s.eval (L.env m V)).toNat :=
  ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, h.word hw hi]
    simp

/-- A region aligned to 32 bytes by its alignment fact. -/
theorem align32 {env : Env} {r : Nat} (h : ((alignFact r 32).1.eval env).toNat < 1) :
    (env.base r).toNat % 32 = 0 := by
  simp only [alignFact, Sym.eval, BinOp.apply] at h
  simp only [ext, low, Width.bits, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq,
    BitVec.toNat_and, BitVec.toNat_ofNat] at h
  rw [show (32 - 1) % 2 ^ 64 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h
  omega

omit [Kraken.Labels] in
/-- An address outside `[c, c + 4096)`. -/
theorem not_lt_sub {a c : BitVec 64} (hc : c.toNat + 4096 ≤ 2 ^ 64)
    (h : a.toNat < c.toNat ∨ c.toNat + 4096 ≤ a.toNat) : ¬ (a - c).toNat < 4096 := by
  rw [BitVec.toNat_sub]
  omega

end

section
variable [Kraken.Labels] {V : Nat → BitVec 64} {m : MachineData} {half : Nat}

/-- The layout's facts at a template: the frame and the block do not wrap, are mapped, and are
apart. -/
theorem lay_facts {T : CutT} (hA : AtCut lay T V m) :
    (reg m .rsp).toNat + 6304 ≤ 2 ^ 64 ∧ (reg m .r15).toNat + 30016 ≤ 2 ^ 64 ∧
    ((reg m .r15).toNat + 30016 ≤ (reg m .rsp).toNat ∨
      (reg m .rsp).toNat + 6304 ≤ (reg m .r15).toNat) ∧
    (∀ i < 6304, (m.dmem.get? (reg m .rsp + BitVec.ofNat 64 i)).isSome) ∧
    (∀ i < 30016, (m.dmem.get? (reg m .r15 + BitVec.ofNat 64 i)).isSome) :=
  ⟨hA.1.noWrap 0 _ _ rfl, hA.1.noWrap 1 _ _ rfl,
    hA.1.disjointOf 1 0 _ _ _ _ (by simp [Layout.env, lay]) (by decide) rfl rfl,
    hA.1.mapped 0 _ _ rfl, hA.1.mapped 1 _ _ rfl⟩

omit [Kraken.Labels] in
theorem wStackOff_eq {x k : Nat} (hx : x < 4) (h0 : (x, k) ≠ (0, 0)) (h2 : (x, k) ≠ (0, 2)) :
    wStackOff x k = 3360 + wOff x k := by
  unfold wStackOff
  split_ifs with a b c
  · exact absurd (by rw [a.1, a.2]) h0
  · exact absurd (by rw [b.1, b.2]) h2
  · omega
  · rfl

/-- **The cofactor loop's inputs at `b91`**: the group's packs and the row's weights, as the
variables give them. -/
theorem cof_in (hh : half < 2) (hA : AtCut lay (T91 half) V m) : CofIn m (eV half V) (wV V) := by
  obtain ⟨hnw0, hnw1, hap, hmap0, hmap1⟩ := lay_facts hA
  have h12 := hA.vreg (t91_v half hh).1
  have h14 := hA.vreg (t91_v half hh).2
  refine
    { eAt := fun x hx h2 q hq j ↦ ?_
      wAt := fun x hx k hk h0 h2 j ↦ ?_
      z12 := fun j ↦ ?_
      z14 := fun j ↦ ?_
      rsp := align32 (hA.align (q := (0, 32)) (by decide))
      r15 := align32 (hA.align (q := (1, 32)) (by decide))
      eMap := fun i hi ↦ by unfold eBase; rw [addr_add]; exact hmap0 _ (by omega)
      wMap := fun i hi ↦ by unfold wBase; rw [addr_add]; exact hmap0 _ (by omega)
      cMap := fun i hi ↦ by unfold cBase; rw [addr_add]; exact hmap1 _ (by omega)
      eNw := ?_, wNw := ?_, cNw := ?_, ceAp := ?_, cwAp := ?_ }
  · have hw := hA.wordAt (t91_e half hh x hx h2 q hq j j.isLt)
    unfold eBase
    rw [addr_add, show 3744 + (512 * x + 32 * q + 8 * j) = 3744 + 512 * x + 32 * q + 8 * j by omega]
    exact hw
  · have hw := hA.wordAt (t91_w hh hx hk h0 h2 j.isLt)
    unfold wBase wV
    rw [addr_add, ← Nat.add_assoc, wStackOff_eq hx h0 h2]
    exact hw
  · rw [h12 j (by show 64 * j.val < 512; have := j.isLt; omega)]
    have hj := j.isLt
    simp only [wV, wStackOff, and_self, ite_true, vlaneAt, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, Sym.eval]
    rfl
  · rw [h14 j (by show 64 * j.val < 512; have := j.isLt; omega)]
    have hj := j.isLt
    simp only [wV, wStackOff, and_self, ite_true, vlaneAt, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, Sym.eval]
    simp
    rfl
  all_goals
    simp only [NoWrap, Apart, eBase, wBase, cBase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The cofactors' bytes: byte `i` of lane `s` of word `k` of cofactor `c` at pack `q` is the
model's (`cofByte`) at its offset. -/
theorem cofByte_eq {env : Env} (hv : env.vars = V) {c kk q s i : Nat} (hk : kk < 4)
    (hq : q < 16) (hs : s < 4) (hi : i < 8) :
    cofByte (eV half V) (wV V) (512 * (4 * c + kk) + 32 * q + 8 * s + i) =
      byteOf ((cofSY half c kk q ⟨s % 4, Nat.mod_lt _ (by decide)⟩).eval env) i := by
  have hE : ∀ x q, evalSY env (eSY half x q) = eV half V x q := fun x q ↦ by
    funext j; simp [evalSY, eSY, eV, Sym.eval, hv]
  have hW : ∀ x, (fun k ↦ evalSY env (wSY x k)) = wV V x := fun x ↦ by
    funext k j; simp [evalSY, wSY, wV, Sym.eval, hv]
  have h1 : (512 * (4 * c + kk) + 32 * q + 8 * s + i) % 512 / 32 = q := by omega
  have h2 : (512 * (4 * c + kk) + 32 * q + 8 * s + i) / 2048 = c := by omega
  have h3 : (512 * (4 * c + kk) + 32 * q + 8 * s + i) / 512 % 4 = kk := by omega
  have h4 : (512 * (4 * c + kk) + 32 * q + 8 * s + i) % 8 = i := by omega
  have h5 : (⟨(512 * (4 * c + kk) + 32 * q + 8 * s + i) % 32 / 8, by omega⟩ : Fin 4) =
      ⟨s % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by simp only; omega)
  unfold cofByte
  simp only [h1, h2, h3, h4, h5]
  show _ = byteOf (evalSY env (cofSY half c kk q) _) i
  congr 1
  unfold cofSY
  by_cases h0 : c = 0
  · simp only [cofVal_eq, h0, ite_true, evalSY_cofactorSY, hE, hW]
  · simp only [cofVal_eq, h0, ite_false, evalSY_cofactorSY, hE, hW]

end

section
variable [Host] {C : Conf} {V : Nat → BitVec 64} {half k : Nat}

/-- **The cofactor loop between the walks**: from `b91` at `T91 half` to `b92` at `T92 half`. -/
theorem cof_step (hp : Placed code k) (hh : half < 2) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b91Offset)) (hA : AtCut lay (T91 half) V st.data) (hC : RgIn C.Rd C.Wr lay V st.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + b92Offset) ∧
      AtCut lay (T92 half) V st'.data ∧ Keeps lay V st.data st'.data) st := by
  have hin := cof_in hh hA
  have hrax : reg st.data .rax = raxAt 0 := (hA.reg (t91_rax half hh)).trans rfl
  refine (cof_loop hp st hpc hin hrax (fun i hi ↦ by
    have := hC 1 (reg st.data .r15) 30016 rfl (21760 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact ⟨this.1, this.2 (by decide)⟩) (fun p hp ↦ by
    have : C.Rd (reg st.data .rsp + _) := (hC 0 _ 6304 rfl (p - reg st.data .rsp).toNat hp).1
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show reg st.data .rsp + (p - reg st.data .rsp) = p by bv_omega] at this)).monoR fun st' ⟨hpc', hrax', hregs, h12, h14, hdf, hmem⟩ ↦
    ⟨hpc', ?_⟩
  obtain ⟨hnw0, hnw1, hap, hmap0, hmap1⟩ := lay_facts hA
  have hat : lay.at st'.data V = lay.at st.data V := by
    have h1 := hregs .rsp (by decide)
    have h2 := hregs .r15 (by decide)
    simp only [NativeRustcX64.reg] at h1 h2
    simp only [Layout.at, lay, List.map_cons, List.map_nil, Base.addr, h1, h2]
  have hreg : (lay.env st'.data V).regions = (lay.env st.data V).regions := hat
  have hbase : ∀ r, (lay.env st'.data V).base r = (lay.env st.data V).base r := fun r ↦ by
    simp only [Env.base, hreg]
  have hcB : (cBase st.data).toNat = (reg st.data .r15).toNat + 21760 := by
    simp only [cBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hout : ∀ a, ¬ (a - cBase st.data).toNat < 4096 → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha ↦ by rw [hmem a, ite_eq_right ha]
  have hkept : ∀ a, (st.data.dmem.get? a).isSome → (st'.data.dmem.get? a).isSome := fun a h ↦ by
    rw [hmem a]; split
    · rfl
    · exact h
  -- A byte of a region of the layout outside the cofactors.
  have hfar : ∀ r o, (r = 0 ∧ o < 6304) ∨ (r = 1 ∧ o < 30016 ∧ (o < 21760 ∨ 25856 ≤ o)) ∨
      ((r = 2 ∨ r = 3) ∧ o < 16) →
      ¬ ((lay.env st.data V).base r + BitVec.ofNat 64 o - cBase st.data).toNat < 4096 := by
    intro r o h
    refine not_lt_sub (by omega) ?_
    rcases h with ⟨rfl, ho⟩ | ⟨rfl, ho, ho'⟩ | ⟨hr, ho⟩
    · rw [lay_base0, toNat_add_ofNat _ _ (by omega)]; omega
    · rw [lay_base1, toNat_add_ofNat _ _ (by omega)]; omega
    · have hR : ∃ b, (lay.env st.data V).regions[r]? = some (b, 16) := by
        rcases hr with rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := hR
      have hnw := hA.1.noWrap r b 16 hb
      have hd := hA.1.disjointOf 1 r _ _ _ _ (by simp [Layout.env, lay]) (by omega) rfl hb
      change (reg st.data .r15).toNat + 30016 ≤ b.toNat ∨ b.toNat + 16 ≤ (reg st.data .r15).toNat at hd
      rw [Env.base_eq hb, toNat_add_ofNat _ _ (by omega)]
      omega
  have hwf : (lay.env st'.data V).WFRo :=
    { noWrap := fun r b n h ↦ hA.1.noWrap r b n (hreg ▸ h)
      mapped := fun r b n h i hi ↦ hkept _ (hA.1.mapped r b n (hreg ▸ h) i hi)
      disjointOf := fun r r' b b' n n' hro hne h1 h2 ↦
        hA.1.disjointOf r r' b b' n n' hro hne (hreg ▸ h1) (hreg ▸ h2) }
  refine ⟨AtCut.of hwf (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_),
    ⟨hat, fun a ha ↦ hout a fun hlt ↦ ?_, fun r b n hb hr i hi ↦ hout _ ?_, hkept, hdf,
      hregs .rbp (by decide)⟩⟩
  -- The registers: RAX `0`, the others kept.
  · simp only [T92, afterCof, List.mem_append, List.mem_filter, List.mem_singleton] at hp
    rcases hp with ⟨hp, hne⟩ | rfl
    · obtain ⟨hl, hc⟩ := (t91_keep half hh).1 p hp
      have hne' : p.1 ≠ .rax := fun h ↦ by rw [h] at hne; exact absurd hne (by decide)
      exact (hregs p.1 hne').trans ((hA.reg hl).trans (eval_closed_at hat hc).symm)
    · show reg st'.data .rax = _
      rw [hrax']
      rfl
  -- The words: the cofactors the model's, the others kept.
  · simp only [T92, afterCof, List.mem_append, List.mem_filter] at hw
    rcases hw with ⟨hw, hnc⟩ | hw
    · obtain ⟨hc, hn, hwi⟩ := (t91_keep half hh).2.1 w hw
      rw [eval_closed_at hat hc, hbase, hout _ (hfar w.r (w.off + i) ?_)]
      · exact hA.word hw hi
      · simp only [wordIn, inCof, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
          decide_eq_false_iff_not] at hwi hnc
        omega
    · simp only [cofWords, List.mem_flatMap, List.mem_map, List.mem_range] at hw
      obtain ⟨c, hc, kk, hk, q, hq, s, hs, rfl⟩ := hw
      change i < 8 at hi
      have ha : (reg st.data .r15 + BitVec.ofNat 64 (21760 + 512 * (4 * c + kk) + 32 * q + 8 * s + i)
          - cBase st.data).toNat = 512 * (4 * c + kk) + 32 * q + 8 * s + i := by
        rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), hcB]
        omega
      show st'.data.dmem.get? ((lay.env st'.data V).base 1 + _) = _
      rw [hbase, lay_base1, hmem, ha, ite_eq_left (by omega)]
      exact congrArg some (cofByte_eq (env := lay.env st'.data V) (V := V) rfl hk hq hs hi)
  -- YMM12 and YMM14 kept.
  · obtain ⟨r, ls⟩ := p
    simp only [T92, afterCof, List.mem_filter, Bool.or_eq_true] at hp
    obtain ⟨hl, hcl⟩ := (t91_keep half hh).2.2 _ hp.1
    have hr : r = .mm12 ∨ r = .mm14 := by
      rcases hp.2 with h | h <;> cases r <;>
        first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)
    intro j hj
    have hj8 : j < 8 := by simp at hj; omega
    have hkeep : lane64 (st'.data.zmms.get512 r) j = lane64 (st.data.zmms.get512 r) j := by
      rcases hr with rfl | rfl
      · exact h12 j hj8
      · exact h14 j hj8
    rw [hkeep, hA.vreg hl j hj]
    exact (eval_closed_at hat (vlaneAt_closed hcl j)).symm
  -- The alignments.
  · rw [eval_closed_at hat (by simp [alignFact, closedB])]
    exact hA.align hq
  -- Memory outside the regions is outside the cofactors.
  · refine ha 1 (reg st.data .r15) 30016 rfl ?_
    rw [BitVec.toNat_sub, hcB] at hlt
    omega
  -- The tables are outside the cofactors.
  · have hr' : r = 2 ∨ r = 3 := by simpa [lay] using hr
    have hb' : (lay.env st.data V).base r = b := Env.base_eq hb
    have hn : n = 16 := by rcases hr' with rfl | rfl <;> simp [Layout.env, Layout.at, lay] at hb <;> exact hb.2.symm
    subst hn
    have := hfar r i (.inr (.inr ⟨hr', hi⟩))
    rwa [hb'] at this
end

end

end ProverX64V3Clmul.KeccakGkr.Skip
