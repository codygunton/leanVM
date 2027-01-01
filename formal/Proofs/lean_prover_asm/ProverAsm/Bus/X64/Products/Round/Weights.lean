module

public import ProverAsm.Bus.X64.Products.Round.Step
public import ProverAsm.Bus.X64.Products.Kit.EqTable
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Round.WeightsWalks
import all ProverAsm.Bus.X64.Products.Round.WeightsWalks
import ProverAsm.Bus.X64.Products.Kit.Walk
import ProverAsm.Bus.X64.Products.Kit.Stops
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The next message's weights are built

`weights`: from the challenge (5433) to the next message's weights (6251): `SplitEq::new` of the point's coordinates from `r + 2` on. Its other ends are refused allocations: of `eq_table`, called twice, and of the block for
the low factors eight at a time, which the code asks of `posix_memalign` itself. The bounds check at 5437 does not fail, since one more round follows.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

section
variable [Host] {rt : Runtime} {S Sr Sc : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m : MachineData} {rw' : List (BitVec 64 × Nat)}
  {lines : Nat → BitVec 64 × Nat} {k : Nat} {s0 st st1 : MachineState} {Q : MachineState → Prop} {j r : Nat} {x y : RoundState} {c : E} {sp : Sponge} {bytes : List UInt8} {B : Bufs} {P R : Buf}
  {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer} {more : List (BitVec 64 × Nat)}

/-- The blocks of a round with the blocks `more`. -/
abbrev allBlocks (g : ProductsArgs) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs) (more : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ more)

omit [Host] in
theorem round_sub {more : List (BitVec 64 × Nat)} : ∀ b ∈ roundBlocks g B P R L, b ∈ allBlocks g B P R L more := fun _ hb ↦
  (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)

omit [Host] in
theorem more_sub : ∀ b ∈ more, b ∈ allBlocks g B P R L more := fun _ hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)

omit [Host] in
theorem cons_perm (b : BitVec 64 × Nat) : (allBlocks g B P R L (b :: more)).Perm (b :: allBlocks g B P R L more) := by
  have := List.perm_middle (l₁ := B.blocks g ++ (P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks)) (a := b) (l₂ := more)
  simpa only [allBlocks, List.append_assoc] using this

omit [Host] in
theorem call_clear {o : Nat} (ho : o = 1472 ∨ o = 672) : roundClear [(0, 0), (o, o + 24)] = true := by rcases ho with rfl | rfl <;> decide +kernel

omit [Host] in
theorem eq_called : (calls.any fun c ↦ c.2 == some eqTableLabel) = true := by decide +kernel

omit [Host] in
theorem eq_plain : eqTableLabel ∉ stopEntries ∧ '@' ∉ eqTableLabel.toList := by decide +kernel

omit [Host] in
theorem memalign_called : (calls.any fun c ↦ c == (5467, some "posix_memalign@GOTPCREL")) = true := by decide +kernel

omit [Host] in
theorem memalign_sym : "posix_memalign" ∈ runtimeSyms := by decide +kernel

/-- **A call of `eq_table`** for the coordinates `zs` of the point, its result at the word `o` of the frame. The walk from `st` to the call at `st1` wrote the return address alone. -/
theorem eq_round (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw') (hl : ∀ b ∈ psRest g, b ∈ σ.live)
    (Qe : EqEntry S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0) (hspec : EqTableAbort rt Sc tb cell sc.off) (hSc : 160 ≤ Sc) (hS : eqStack Sc + 3184 ≤ S)
    (h : InRound rt S σ T pool wp tb cell sc g m0 j r 0 x y c sp bytes more σ' lines B P R L ls st.data)
    (hk1 : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ' lines (allBlocks g B P R L more) st1.data) (hf1 : FrSame m0 [(0, 0)] st.data.dmem st1.data.dmem)
    (hq1 : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) (hrbp : reg st1.data .rbp = reg st.data .rbp) (hpc : st1.pc = Kraken.label! eqTableLabel) {o : Nat} (ho : o = 1472 ∨ o = 672)
    (hdi : reg st1.data .rdi = gf m0 o) {ys zs ws : List E} (hpt : x.s.point = ys ++ (zs ++ ws)) (hsi : reg st1.data .rsi = off P.ptr (24 * ys.length)) (hdx : reg st1.data .rdx = BitVec.ofNat 64 zs.length)
    (hlen : zs.length < 59) (hs : Reaches s0 st1)
    (cont : ∀ st' σ'' lines'' buf, st'.pc = retOf st1.data → InRound rt S σ T pool wp tb cell sc g m0 j r 0 x y c sp bytes ((buf, 24 * 2 ^ zs.length) :: more) σ'' lines'' B P R L ls st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) → FW m0 st'.data o (2 ^ zs.length) → FW m0 st'.data (o + 8) buf.toNat → FW m0 st'.data (o + 16) (2 ^ zs.length) →
      EsAt st'.data.dmem buf (eqTable zs).toList → buf ≠ 0 → buf.toNat % 8 = 0 → FrSame m0 [(0, 0), (o, o + 24)] st.data.dmem st'.data.dmem → OwnSame more st.data.dmem st'.data.dmem → Reaches s0 st' →
      Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st') : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st1 := by
  have hk := (kept_body H).mp h.walking.kept
  have ho1 : OwnSame (allBlocks g B P R L more) st.data.dmem st1.data.dmem := fun b hb q hq ↦ hq1 q (hk.own_stk H hb hq)
  have hle := h.point.2.1.le
  have hpl : x.s.point.length = ys.length + (zs.length + ws.length) := by rw [hpt, List.length_append, List.length_append]
  have hP : zs.length ≠ 0 → P.block 24 = [(P.ptr, 24 * P.cap)] := fun h0 ↦ by rw [Buf.block, ite_eq_right (by omega)]
  have inP : ∀ b ∈ P.block 24, b ∈ allBlocks g B P R L more := fun _ hb ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
  have hes := es_part (Ag.es h.point.2.2 (Buf.ag ho1 inP hle)) hpt
  refine eq_table_step H Qe hspec hSc hS hk1 hpc hdi (by omega) hdx hlen (by rw [hsi]; exact hes) (b := (P.ptr, 24 * P.cap)) (fun h0 ↦ ⟨inP _ (by rw [hP h0]; exact List.mem_singleton_self _), fun q hq ↦ ?_⟩) hs
    (fun st' h2 h3 ↦ .inr (sub_stop eq_called eq_plain hs hpc h2 h3)) fun st' σ'' lines'' buf hk2 ha w0 w1 w2 hv hb0 hb8 ↦ ?_
  · rw [hsi] at hq
    have hlt : (q - off P.ptr (24 * ys.length)).toNat < 24 * zs.length := hq
    have e : q = P.ptr + BitVec.ofNat 64 (24 * ys.length + (q - off P.ptr (24 * ys.length)).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    rw [e]
    exact inRange_lt' (by simp only; omega)
  · have hff : FrSame m0 [(0, 0), (o, o + 24)] st.data.dmem st'.data.dmem := hf1.trans ha.frame
    have hoo := ho1.trans ha.blocks
    exact cont st' σ'' lines'' buf ha.pc (h.step H hr hl ((kept_body H).mpr (hk2.perm (cons_perm _))) ((ha.regs .rbp rfl).trans hrbp) hff (call_clear ho) (hoo.sub round_sub)
      fun q hq ↦ (ha.written q hq id).trans (hq1 q fun hx ↦ H.stk_blocks hx (inl_reg hq))) ha.regs w0 w1 w2 hv hb0 hb8 hff (hoo.sub more_sub) ha.reach

/-! ## The copy of the low factors -/

/-- **The block `e` for `s` factors, eight at a time.** -/
structure EightOk (e : Buf) (s : Nat) : Prop where
  cap : e.cap = s / 8
  ne : e.ptr ≠ 0
  aligned : e.ptr.toNat % 64 = 0
  wrap : NoWrap e.ptr (192 * e.cap)

/-- **Between the two calls of `eq_table`**: the low factors `lo` are in the block at `b1`, and the first `i` groups of eight are copied to `e`. R12 is the address `a` of the coordinates, whose number is `n`; R15 is the
number `b` of the low ones. -/
structure Mid (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (j r : Nat) (x y : RoundState) (c : E) (sp : Sponge) (bytes : List UInt8)
    (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs) (ls : Fin 3 → Layer) (a b1 : BitVec 64) (n b : Nat) (e : Buf) (lo : Array E) (i : Nat) (m : MachineData) : Prop where
  round : InRound rt S σ T pool wp tb cell sc g m0 j r 0 x y c sp bytes (e.block 192 ++ [(b1, 24 * lo.size)]) σ' lines B P R L ls m
  r13 : reg m .r13 = BitVec.ofNat 64 (2 ^ 59)
  r12 : reg m .r12 = a
  r14 : reg m .r14 = e.ptr
  r15 : reg m .r15 = BitVec.ofNat 64 b
  rbx : reg m .rbx = b1
  left : FW m0 m 160 n
  eights : FW m0 m 128 e.cap
  size : FW m0 m 224 lo.size
  cap : FW m0 m 1472 lo.size
  low : EsAt m.dmem b1 lo.toList
  lanes : ∀ u < i, X8At m.dmem (off e.ptr (192 * u)) fun q ↦ lo.getD (8 * u + q) 0

variable {a b1 : BitVec 64} {n b : Nat} {e : Buf} {lo : Array E}

/-- The values of the ghosts at the head of the copy. -/
def laneGhosts (m : MachineData) (b1 : BitVec 64) (e : Buf) (lo : Array E) (i : Nat) : List (BitVec 64) :=
  [reg m .rbp, reg m .r13, reg m .r12, e.ptr, reg m .r15, b1, BitVec.ofNat 64 (192 * i + 160), BitVec.ofNat 64 (e.cap - i), off b1 (192 * i), off e.ptr (192 * i), 0, 0] ++
    (List.range 24).map fun w ↦ limbWord (lo.getD (8 * i + w / 3) 0) ⟨w % 3, Nat.mod_lt _ (by decide)⟩

omit [Host] in
theorem lane_var {m : MachineData} {i w : Nat} (hw : w < 24) : ghosts m0 (laneGhosts m b1 e lo i) (30 + w) = limbWord (lo.getD (8 * i + w / 3) 0) ⟨w % 3, Nat.mod_lt _ (by decide)⟩ := by
  unfold ghosts laneGhosts
  rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil, List.getElem?_map]
  rw [List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  have e : 30 + w - 18 - 12 = w := by omega
  congr 1 <;> simp only [e]

omit [Host] in
/-- The bytes that a turn writes, by groups, registers and lanes. -/
theorem lanes_written : ∀ h < 2, ∀ (k : Fin 3) (j : Fin 4) (t : Nat), t < 8 →
    findWrite 2 (96 * h + (32 * k.val + 8 * j.val + t)) Weights.wLanes.S0.mem = some (Weights.joinS (.var (30 + (3 * (4 * h + j.val) + k.val))), t) := by
  decide +kernel

omit [Host] in
theorem align_lane {p : BitVec 64} {i : Nat} (h : p.toNat % 64 = 0) : BinOp.apply .and .W64 (off p (192 * i) + BitVec.ofInt 64 0) (BitVec.ofNat 64 31) = 0 := by
  rw [Lin.and_apply, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, off, BitVec.toNat_add, BitVec.toNat_ofNat]
  show _ = 0
  omega

/-- **One turn of the copy**: eight factors more. -/
theorem lane_turn (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw') (hl : ∀ b ∈ psRest g, b ∈ σ.live)
    (hp : Placed productsCode k) (he : EightOk e lo.size) {i : Nat} (hi : i < e.cap) (hcap : e.cap < 2 ^ 57) (hpc : st.pc = Host.addrOf (k + 6194))
    (h : Mid rt S σ T pool wp tb cell sc g m0 j r x y c sp bytes σ' lines B P R L ls a b1 n b e lo i st.data) (hax : reg st.data .rax = BitVec.ofNat 64 (192 * i + 160)) (hcx : reg st.data .rcx = BitVec.ofNat 64 (e.cap - i))
    (hs : Reaches s0 st)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc g m0 j r x y c sp bytes σ' lines B P R L ls a b1 n b e lo (i + 1) st'.data → reg st'.data .rax = BitVec.ofNat 64 (192 * (i + 1) + 160) →
      reg st'.data .rcx = BitVec.ofNat 64 (e.cap - (i + 1)) → st'.pc = Host.addrOf (k + if i + 1 = e.cap then 6228 else 6194) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have h0 := h.round
  have hk := (kept_body H).mp h0.walking.kept
  have hdp := H.depth
  have hw := he.wrap
  have hbe : e.block 192 = [(e.ptr, 192 * e.cap)] := by rw [Buf.block, ite_eq_right (by omega)]
  have hcs := he.cap
  have m1 : (b1, 24 * lo.size) ∈ allBlocks g B P R L (e.block 192 ++ [(b1, 24 * lo.size)]) := more_sub _ (List.mem_append_right _ (List.mem_singleton_self _))
  have m2 : (e.ptr, 192 * e.cap) ∈ allBlocks g B P R L (e.block 192 ++ [(b1, 24 * lo.size)]) := more_sub _ (List.mem_append_left _ (by rw [hbe]; exact List.mem_singleton_self _))
  have hne : (b1, 24 * lo.size) ≠ (e.ptr, 192 * e.cap) := fun hx ↦ by
    have h1 := (List.nodup_append.mp (List.nodup_append.mp (own_nodup hk)).2.1).2.1
    rw [hbe, List.singleton_append, ← hx] at h1
    exact (List.nodup_cons.mp h1).1 (List.mem_singleton_self _)
  have s1 : Seen S m0 st.data.dmem (off b1 (192 * i), 192) := (own_seen H hk m1).part (by simp only; omega) (by decide)
  have s2 : Seen S m0 st.data.dmem (off e.ptr (192 * i), 192) := (own_seen H hk m2).part (by simp only; omega) (by decide)
  have in1 : ∀ q, InRange (off b1 (192 * i)) 192 q → InRange b1 (24 * lo.size) q := fun q hq ↦ by
    have h1 : (q - off b1 (192 * i)).toNat < 192 := hq
    have e : q = b1 + BitVec.ofNat 64 (192 * i + (q - off b1 (192 * i)).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    rw [e]; exact inRange_lt' (by omega)
  have in2 : ∀ q, InRange (off e.ptr (192 * i)) 192 q → InRange e.ptr (192 * e.cap) q := fun q hq ↦ by
    have h1 : (q - off e.ptr (192 * i)).toNat < 192 := hq
    have e : q = e.ptr + BitVec.ofNat 64 (192 * i + (q - off e.ptr (192 * i)).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    rw [e]; exact inRange_lt' (by omega)
  have hrs : Weights.lanes.regions (ghosts m0 (laneGhosts st.data b1 e lo i)) = frameReg m0 :: [(off b1 (192 * i), 192), (off e.ptr (192 * i), 192)] := rfl
  have hseen : ∀ r ∈ [(off b1 (192 * i), 192), (off e.ptr (192 * i), 192)], Seen S m0 st.data.dmem r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact s1
    · exact s2
  have hpw : [(off b1 (192 * i), 192), (off e.ptr (192 * i), 192)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
    List.pairwise_pair.mpr (Fragment.apart_of_disjoint s1.pos s2.pos s1.noWrap s2.noWrap fun q hq hq' ↦ hne (own_eq hk m1 m2 (in1 q hq) (in2 q hq')))
  have hsz : ∀ w < 24, 8 * i + w / 3 < lo.size := fun w hw ↦ by omega
  -- The common end of the two leaves.
  have fin : ∀ (c0 : List (SBool × Bool)) (stp : Stop) (st1 : MachineState),
      (Leaf.mk c0 Weights.wLanes.S0 stp).Holds (Weights.lanes.envAt k (ghosts m0 (laneGhosts st.data b1 e lo i)) st.data) k st1 →
      Mid rt S σ T pool wp tb cell sc g m0 j r x y c sp bytes σ' lines B P R L ls a b1 n b e lo (i + 1) st1.data ∧ reg st1.data .rax = BitVec.ofNat 64 (192 * (i + 1) + 160) ∧
        reg st1.data .rcx = BitVec.ofNat 64 (e.cap - (i + 1)) := by
    intro c0 stp st1 hl1
    have g1 : Weights.wLanes.S0.reg .rsp = some (.ptr 0 (8 : Nat)) := by decide +kernel
    have g2 : Weights.wLanes.S0.reg .rbp = some (.var 18) := by decide +kernel
    have g3 : Weights.wLanes.S0.reg .r13 = some (.var 19) := by decide +kernel
    have g4 : Weights.wLanes.S0.reg .r12 = some (.var 20) := by decide +kernel
    have g5 : Weights.wLanes.S0.reg .r14 = some (.var 21) := by decide +kernel
    have g6 : Weights.wLanes.S0.reg .r15 = some (.var 22) := by decide +kernel
    have g7 : Weights.wLanes.S0.reg .rbx = some (.var 23) := by decide +kernel
    have g8 : Weights.wLanes.S0.reg .rax = some (.bin .add .W64 (.lit 192) (.var 24)) := by decide +kernel
    have g9 : Weights.wLanes.S0.reg .rcx = some (.bin .sub .W64 (.var 25) (.lit 1)) := by decide +kernel
    have g10 : writesWithin Weights.wLanes.S0 [(2, 0, 192)] = true := by decide +kernel
    obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs hseen hpw hl1 g1 (f' := depth m0) (by omega) g10 (fun p hp' ↦ by
      rw [List.mem_singleton.mp hp']
      refine .inr ⟨by decide, fun b' n' hb' ↦ ?_⟩
      rw [hrs] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact ⟨le_rfl, fun q hq ↦ .inr ⟨_, m2, in2 q hq⟩⟩)
    have hq : ∀ q, ¬ scratchRet m0 S q → ¬ InRange (off e.ptr (192 * i)) 192 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq hx ↦ hq1 q hq fun p hp' _ b' n' hb' hy ↦ by
      rw [List.mem_singleton.mp hp'] at hb' hy
      rw [hrs] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact hx ((inRange_iff s2.noWrap).mpr (by simp only at hy; omega))
    have hoth : ∀ b' ∈ allBlocks g B P R L (e.block 192 ++ [(b1, 24 * lo.size)]), b' ≠ (e.ptr, 192 * e.cap) → ∀ q, InRange b'.1 b'.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun b' hb' hn q hq' ↦
      hq q (hk.own_stk H hb' hq') fun hx ↦ hn (own_eq hk hb' m2 hq' (in2 q hx))
    have hnr : ∀ b' ∈ roundBlocks g B P R L, b' ≠ (e.ptr, 192 * e.cap) := fun b' hb' hx ↦ by
      have h1 := own_nodup hk
      rw [show B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ (e.block 192 ++ [(b1, 24 * lo.size)])) =
        roundBlocks g B P R L ++ (e.block 192 ++ [(b1, 24 * lo.size)]) by simp only [roundBlocks, List.append_assoc]] at h1
      exact (List.nodup_append.mp h1).2.2 b' hb' (e.ptr, 192 * e.cap) (List.mem_append_left _ (by rw [hbe]; exact List.mem_singleton_self _)) hx
    have hff : FrSame m0 [] st.data.dmem st1.data.dmem := hf1
    have w : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st.data o v → FW m0 st1.data o v := fun ho hv ↦ hff.word rfl ho hv
    have X : X8At st1.data.dmem (off e.ptr (192 * i)) fun q ↦ lo.getD (8 * i + q) 0 := by
      refine x8_of_writes hl1.1 (show (Weights.lanes.regions _)[2]? = _ from rfl) (fun u hu k' ↦ ?_) lanes_written
      have := lane_var (m0 := m0) (m := st.data) (b1 := b1) (e := e) (lo := lo) (i := i) (w := 3 * u + k'.val) (by omega)
      refine Eq.trans this ?_
      have e1 : (3 * u + k'.val) / 3 = u := by omega
      have e2 : (3 * u + k'.val) % 3 = k'.val := by omega
      congr 1 <;> simp only [e1, e2]
    refine ⟨{
      round := h0.step H hr hl ((kept_body H).mpr hk1) (tmpl_reg hl1 g2) hff (by decide +kernel) (fun b' hb' q hq' ↦ hoth b' (round_sub b' hb') (hnr b' hb') q hq')
        fun q hq' ↦ hq q (fun hx ↦ H.stk_blocks hx (inl_reg hq')) fun hx ↦ hk.own_rw H m2 (in2 q hx) hq'
      r13 := (tmpl_reg hl1 g3).trans h.r13
      r12 := (tmpl_reg hl1 g4).trans h.r12
      r14 := tmpl_reg hl1 g5
      r15 := (tmpl_reg hl1 g6).trans h.r15
      rbx := tmpl_reg hl1 g7
      left := w (by decide) h.left
      eights := w (by decide) h.eights
      size := w (by decide) h.size
      cap := w (by decide) h.cap
      low := Ag.es h.low fun t ht ↦ hoth _ m1 hne _ (inRange_lt' (by rwa [Array.length_toList] at ht))
      lanes := fun u hu ↦ ?_ }, ?_, ?_⟩
    · by_cases hui : u = i
      · rw [hui]; exact X
      · refine x8_keep (h.lanes u (by omega)) fun t ht ↦ hq _ (hk.own_stk H m2 ?_) fun hx ↦ ?_
        · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact inRange_lt' (by simp only; omega)
        · unfold NoWrap at hw
          have a1 : (off e.ptr (192 * i)).toNat = e.ptr.toNat + 192 * i := toNat_add_ofNat _ _ (by omega)
          rw [inRange_iff s2.noWrap, a1, off, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at hx
          omega
    · refine (tmpl_reg hl1 g8).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (BitVec.ofNat 64 (192 * i + 160)) = _
      rw [Lin.add_apply, ← BitVec.ofNat_add, show 192 + (192 * i + 160) = 192 * (i + 1) + 160 by omega]
    · refine (tmpl_reg hl1 g9).trans ?_
      show BinOp.apply .sub .W64 (BitVec.ofNat 64 (e.cap - i)) (BitVec.ofNat 64 1) = _
      rw [sub_apply]
      refine ofNat_of_toNat ?_
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  have hsub : BinOp.apply .sub .W64 (BitVec.ofNat 64 (e.cap - i)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (e.cap - (i + 1)) := by
    rw [sub_apply]
    refine ofNat_of_toNat ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine tmpl_walk H hk hp Weights.wLanes hrs hseen hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun p hp' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial⟩ hs
    ⟨fun st1 hl1 hs1 ↦ ?_, fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · simp only [Weights.lanes, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.walking.kept.rsp.trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
    · rfl
    · exact h.r14
    · rfl
    · exact h.rbx
    · exact hax
    · exact hcx
  · obtain ⟨w', hw1, rfl⟩ := List.mem_map.mp hw'
    have hw1 := List.mem_range.mp hw1
    have h2 := hsz w' hw1
    show ByteWord st.data.dmem ((Weights.lanes.envAt k _ st.data).base 1 + BitVec.ofNat 64 (8 * w')) 8 (ghosts m0 _ (30 + w'))
    rw [lane_var hw1, base_at (i := 0) hrs rfl]
    have h3 := limb_word (es_one h.low (i := 8 * i + w' / 3) (by rwa [Array.length_toList])) ⟨w' % 3, Nat.mod_lt _ (by decide)⟩
    have e1 : off (off b1 (24 * (8 * i + w' / 3))) (8 * (w' % 3)) = off b1 (192 * i) + BitVec.ofNat 64 (8 * w') := by
      simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    simp only [e1, Array.getElem_toList] at h3
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
  · simp only [Weights.lanes, List.mem_cons, List.not_mem_nil, or_false] at hp'
    have key : ∀ q : BitVec 64, BinOp.apply .add .W64 q (BitVec.ofNat 64 (192 * i + 160)) = off q (192 * i) + BitVec.ofInt 64 160 := fun q ↦ by
      rw [Lin.add_apply, off, BitVec.add_assoc, show BitVec.ofInt 64 160 = BitVec.ofNat 64 160 by decide, ← BitVec.ofNat_add]
    rcases hp' with rfl | rfl
    · exact (key b1).trans (congrArg (· + _) (base_at (i := 0) hrs rfl).symm)
    · exact (key e.ptr).trans (congrArg (· + _) (base_at (i := 1) hrs rfl).symm)
  · rw [List.mem_singleton.mp hp']
    show (BinOp.apply .and .W64 ((Weights.lanes.envAt k _ st.data).base 2 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    rw [base_at (i := 1) hrs rfl, align_lane he.aligned]
    decide
  · obtain ⟨a1, a2, a3⟩ := fin _ _ st1 hl1
    have e1 : (!CmpOp.eq.apply .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (e.cap - i)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true := hl1.2.1.1
    rw [hsub] at e1
    have e2 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (e.cap - (i + 1))) (BitVec.ofNat 64 0) = false := by simpa using e1
    have := of_decide_eq_false (cmp_eq (by omega) (by decide) e2).symm
    exact cont st1 a1 a2 a3 (by rw [ite_eq_right (by omega)]; exact hl1.2.2) hs1
  · obtain ⟨a1, a2, a3⟩ := fin _ _ st1 hl1
    have e1 : (!CmpOp.eq.apply .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (e.cap - i)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false := hl1.2.1.1
    rw [hsub] at e1
    have e2 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (e.cap - (i + 1))) (BitVec.ofNat 64 0) = true := by simpa using e1
    have := of_decide_eq_true (cmp_eq (by omega) (by decide) e2).symm
    exact cont st1 a1 a2 a3 (by rw [ite_eq_left (by omega)]; exact hl1.2.2) hs1

/-- **The copy of the low factors**, from its head with `i` groups done. -/
theorem lanes_run (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw') (hl : ∀ b ∈ psRest g, b ∈ σ.live)
    (hp : Placed productsCode k) (he : EightOk e lo.size) (hcap : e.cap < 2 ^ 57)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc g m0 j r x y c sp bytes σ' lines B P R L ls a b1 n b e lo e.cap st'.data → st'.pc = Host.addrOf (k + 6228) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    ∀ (d i : Nat) (st : MachineState), i + (d + 1) = e.cap → st.pc = Host.addrOf (k + 6194) → Mid rt S σ T pool wp tb cell sc g m0 j r x y c sp bytes σ' lines B P R L ls a b1 n b e lo i st.data →
      reg st.data .rax = BitVec.ofNat 64 (192 * i + 160) → reg st.data .rcx = BitVec.ofNat 64 (e.cap - i) → Reaches s0 st → Eventually (step1 Host.exe) Q st
  | 0, i, st, hd, hpc, h, hax, hcx, hs => lane_turn H hr hl hp he (by omega) hcap hpc h hax hcx hs fun st' h' _ _ hpc' hs' ↦ by
    rw [ite_eq_left (by omega)] at hpc'
    exact cont st' (by rw [← hd]; exact h') hpc' hs'
  | d + 1, i, st, hd, hpc, h, hax, hcx, hs => lane_turn H hr hl hp he (by omega) hcap hpc h hax hcx hs fun st' h' hax' hcx' hpc' hs' ↦ by
    rw [ite_eq_right (by omega)] at hpc'
    exact lanes_run H hr hl hp he hcap cont d (i + 1) st' (by omega) hpc' h' hax' hcx' hs'

/-! ## The stretch -/

omit [Host] in
/-- What `testl` says of an answer in EAX. -/
theorem test32 (v : BitVec 64) : CmpOp.eq.apply .W32 (BinOp.apply .and .W32 v v) (BitVec.ofNat 64 0) = decide (v.setWidth 32 = 0) := by
  show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 v &&& BitVec.setWidth 32 v)) == BitVec.setWidth 32 (BitVec.ofNat 64 0)) = _
  rw [BitVec.and_self, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact Iff.rfl

omit [Host] in
theorem test64 (v : BitVec 64) : CmpOp.eq.apply .W64 (BinOp.apply .and .W64 v v) (BitVec.ofNat 64 0) = decide (v = 0) := by
  show (BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.setWidth 64 v &&& BitVec.setWidth 64 v)) == BitVec.setWidth 64 (BitVec.ofNat 64 0)) = _
  simp only [BitVec.and_self, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact Iff.rfl

/-- **The high factors, and the whole `SplitEq` at 1728**: from 6228 to 6251. -/
theorem high_run (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw') (hl : ∀ b ∈ psRest g, b ∈ σ.live)
    (hp : Placed productsCode k) (Qe : EqEntry S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0) (hspec : EqTableAbort rt Sc tb cell sc.off) (hSc : 160 ≤ Sc) (hS : eqStack Sc + 3184 ≤ S)
    (he : EightOk e lo.size) (hm : r + 1 < g.D - leftAt g.D j) {ys zs ws : List E} (hpt : x.s.point = ys ++ (zs ++ ws)) (hyl : ys.length = r + 2) (hzl : zs.length = b) (hwl : ws.length < 59) (hzl' : zs.length < 59)
    (hlo : lo = eqTable zs) (hW : nextWeights x r = ⟨eqTable zs, eqTable ws, b⟩) (ha1 : a = off P.ptr (24 * (r + 2))) (hb1 : b1 ≠ 0 ∧ b1.toNat % 8 = 0)
    (h : Mid rt S σ T pool wp tb cell sc g m0 j r x y c sp bytes σ' lines B P R L ls a b1 (zs.length + ws.length) b e lo e.cap st.data) (hpc : st.pc = Host.addrOf (k + 6228)) (hs : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ At k 6251 (WeightsHere rt S σ T pool wp tb cell sc g m0 j r) st ∨ ProductsRefused k s0 st) st := by
  have h0 := h.round
  have hk := (kept_body H).mp h0.walking.kept
  have hdp := H.depth
  have hsz : lo.size = 2 ^ zs.length := by rw [hlo, ProverAsm.Model.Gkr.size_eqTable]
  have hp1 : 2 ^ zs.length ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 ^ ws.length ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hrs : Weights.high.regions (ghosts m0 [reg st.data .rbp, reg st.data .r13, a, e.ptr, BitVec.ofNat 64 b, b1, BitVec.ofNat 64 (zs.length + ws.length), BitVec.ofNat 64 lo.size]) = frameReg m0 :: [] := rfl
  refine tmpl_walk H hk hp Weights.wHigh hrs (fun _ hr ↦ by cases hr) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp')
    ⟨rfl, trivial⟩ hs ⟨fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · simp only [Weights.high, Weights.cut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl
    · exact h0.walking.kept.rsp.trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
    · exact h.r12
    · exact h.r14
    · exact h.r15
    · exact h.rbx
  · simp only [Weights.high, Weights.cut, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact frame_in H hrs (ByteWord.ofNat h.left)
    · exact frame_in H hrs (ByteWord.ofNat h.cap)
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs (fun _ hr ↦ by cases hr) .nil hl1 (show Weights.wHigh.S0.reg .rsp = some (.ptr 0 (0 : Nat)) by decide +kernel) (f' := depth m0 + 8) (by omega) (lim := [(0, 0, 8)])
    (by decide +kernel) (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact .inl ⟨rfl, by decide⟩)
  have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦ absurd (by rw [List.mem_singleton.mp hp']) hne
  refine eq_round H hr hl Qe hspec hSc hS h0 hk1 hf1 hq (tmpl_reg hl1 (show Weights.wHigh.S0.reg .rbp = some (.var 18) by decide +kernel)) hl1.2.2.1 (o := 672) (.inr rfl)
    ((tmpl_reg hl1 (show Weights.wHigh.S0.reg .rdi = some (.ptr 0 ((672 + 8 : Nat) : Int)) by decide +kernel)).trans (frame_ptr H hrs 672)) (ys := ys ++ zs) (zs := ws) (ws := []) (by rw [hpt, List.append_nil, List.append_assoc])
    ?_ ?_ hwl hs1 fun st2 σ2 lines2 b2 p2 h2 r2 w0 w1 w2 hv hb0 hb8 f2 o2 s2 ↦ ?_
  · rw [(tmpl_reg hl1 (show Weights.wHigh.S0.reg .rsi = some Weights.highS by decide +kernel)).trans (highS_eval (b := b) rfl), List.length_append, hyl, hzl]
    show off a (24 * b) = _
    rw [ha1]
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  · refine (tmpl_reg hl1 (show Weights.wHigh.S0.reg .rdx = some (.bin .sub .W64 (.var 24) (.var 22)) by decide +kernel)).trans ?_
    show BinOp.apply .sub .W64 (BitVec.ofNat 64 (zs.length + ws.length)) (BitVec.ofNat 64 b) = _
    rw [sub_apply]
    refine ofNat_of_toNat ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  -- After the second table: the words are put together at 1728.
  have hk2 := (kept_body H).mp h2.walking.kept
  have v1 := h.size
  have g224 : FW m0 st2.data 224 lo.size := f2.word (by decide) (by decide) h.size
  have g128 : FW m0 st2.data 128 e.cap := f2.word (by decide) (by decide) h.eights
  have reg2 : ∀ {r' : Reg64} {v : Sym}, calleeSaved r' = true → Weights.wHigh.S0.reg r' = some v → reg st2.data r' = v.eval (Weights.high.envAt k (ghosts m0 [reg st.data .rbp, reg st.data .r13, a, e.ptr, BitVec.ofNat 64 b, b1,
      BitVec.ofNat 64 (zs.length + ws.length), BitVec.ofNat 64 lo.size]) st.data) := fun h1 h2 ↦ (r2 _ h1).trans (tmpl_reg hl1 h2)
  have hrs2 : Weights.last.regions (ghosts m0 [reg st2.data .rbp, reg st2.data .r13, BitVec.ofNat 64 lo.size, e.ptr, BitVec.ofNat 64 b, b1, BitVec.ofNat 64 lo.size, BitVec.ofNat 64 e.cap, BitVec.ofNat 64 (2 ^ ws.length), b2,
      BitVec.ofNat 64 (2 ^ ws.length)]) = frameReg m0 :: [] := rfl
  refine tmpl_walk H hk2 hp Weights.wLast hrs2 (fun _ hr ↦ by cases hr) .nil (p2.trans hl1.2.2.2) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp')
    (fun _ hp' ↦ by cases hp') ⟨trivial, trivial⟩ s2 ⟨fun st3 hl3 _ ↦ ?_, trivial⟩
  · simp only [Weights.last, Weights.cut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl
    · exact h2.walking.kept.rsp.trans (frame_ptr H hrs2 0).symm
    · rfl
    · rfl
    · exact reg2 rfl (show Weights.wHigh.S0.reg .r12 = some (.var 25) by decide +kernel)
    · exact reg2 rfl (show Weights.wHigh.S0.reg .r14 = some (.var 21) by decide +kernel)
    · exact reg2 rfl (show Weights.wHigh.S0.reg .r15 = some (.var 22) by decide +kernel)
    · exact reg2 rfl (show Weights.wHigh.S0.reg .rbx = some (.var 23) by decide +kernel)
  · simp only [Weights.last, Weights.cut, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl
    · exact frame_in H hrs2 (ByteWord.ofNat g224)
    · exact frame_in H hrs2 (ByteWord.ofNat g128)
    · exact frame_in H hrs2 (ByteWord.ofNat w0)
    · exact frame_in H hrs2 (ByteWord.of w1 rfl)
    · exact frame_in H hrs2 (ByteWord.ofNat w2)
  obtain ⟨hk3, hf3, hq3⟩ := tmpl_leaf H hk2 hrs2 (fun _ hr ↦ by cases hr) .nil hl3 (show Weights.wLast.S0.reg .rsp = some (.ptr 0 (8 : Nat)) by decide +kernel) (f' := depth m0) (by omega) (lim := [(0, 1736, 1816)])
    (by decide +kernel) (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact .inl ⟨rfl, by decide⟩)
  have hq' : ∀ q, ¬ scratchRet m0 S q → st3.data.dmem.get? q = st2.data.dmem.get? q := fun q hq ↦ hq3 q hq fun p hp' hne ↦ absurd (by rw [List.mem_singleton.mp hp']) hne
  have hoo : OwnSame _ st2.data.dmem st3.data.dmem := fun b hb q hq ↦ hq' q (hk2.own_stk H hb hq)
  have h3 := h2.step H hr hl ((kept_body H).mpr hk3) (tmpl_reg hl3 (show Weights.wLast.S0.reg .rbp = some (.var 18) by decide +kernel)) hf3 (by decide +kernel) (hoo.sub round_sub)
    fun q hq ↦ hq' q fun hx ↦ H.stk_blocks hx (inl_reg hq)
  let W : EqBufs := ⟨⟨b1, lo.size⟩, ⟨b2, 2 ^ ws.length⟩, e⟩
  have hWb : W.blocks.Perm ((b2, 24 * 2 ^ ws.length) :: (e.block 192 ++ [(b1, 24 * lo.size)])) := by
    have e1 : (Buf.mk b1 lo.size).block 24 = [(b1, 24 * lo.size)] := by rw [Buf.block, ite_eq_right (by have := Nat.two_pow_pos zs.length; simp only; omega)]
    have e2 : (Buf.mk b2 (2 ^ ws.length)).block 24 = [(b2, 24 * 2 ^ ws.length)] := by rw [Buf.block, ite_eq_right (by have := Nat.two_pow_pos ws.length; simp only; omega)]
    show ((Buf.mk b1 lo.size).block 24 ++ (Buf.mk b2 (2 ^ ws.length)).block 24 ++ e.block 192).Perm _
    rw [e1, e2, List.perm_iff_count]
    intro z
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  have o3 : OwnSame (e.block 192 ++ [(b1, 24 * lo.size)]) st.data.dmem st3.data.dmem := o2.trans (hoo.sub fun _ hb ↦ more_sub _ (List.mem_cons_of_mem _ hb))
  have wd : ∀ {o : Nat} {i : Nat} {v n : Nat}, hasWord Weights.last Weights.wLast.S0 0 (o + 8) (.var i) = true →
      ((Sym.var i).eval (Weights.last.envAt k (ghosts m0 [reg st2.data .rbp, reg st2.data .r13, BitVec.ofNat 64 lo.size, e.ptr, BitVec.ofNat 64 b, b1, BitVec.ofNat 64 lo.size, BitVec.ofNat 64 e.cap, BitVec.ofNat 64 (2 ^ ws.length), b2,
      BitVec.ofNat 64 (2 ^ ws.length)]) st2.data)).toNat = v → o = 1728 + n → UsizeAt st3.data.dmem (off (gf m0 1728) n) v := fun h1 h2 h3 ↦ by
    have := tmpl_word H hrs2 hl3 h1
    rw [h2, h3, gf_add] at this
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt this (by rw [← h2]; exact BitVec.isLt _)
  have nat : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have hcs := he.cap
  have hbl : b < 59 := by omega
  have sz2 : (eqTable ws).size = 2 ^ ws.length := ProverAsm.Model.Gkr.size_eqTable _
  have off2 : ∀ p n n', off (off p n) n' = off p (n + n') := fun p n n' ↦ by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hww : WeightsAt st3.data.dmem (gf m0 1728) W (nextWeights x r) := by
    rw [hW]
    refine ⟨⟨⟨?_, wd (o := 1736) (i := 23) (by decide +kernel) rfl rfl, ?_, ?_, ?_, hb1.1, hb1.2⟩, ?_⟩, ⟨⟨?_, ?_, ?_, ?_, ?_, hb0, hb8⟩, ?_⟩, ⟨⟨?_, ?_, ?_, ?_, ?_, he.ne, ?_⟩, he.aligned, ?_, fun u hu ↦ ?_⟩, ?_⟩
    · have := wd (o := 1728) (i := 20) (n := 0) (v := lo.size) (by decide +kernel) (nat (by omega)) rfl
      rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · rw [← hlo]; exact wd (o := 1744) (i := 24) (by decide +kernel) (nat (by omega)) rfl
    · show (eqTable zs).size ≤ lo.size
      rw [hlo]
    · show lo.size < _; omega
    · rw [← hlo]
      refine Ag.es h.low fun t ht ↦ o3 _ (List.mem_append_right _ (List.mem_singleton_self _)) _ (inRange_lt' (by rwa [Array.length_toList] at ht))
    · exact wd (o := 1752) (i := 26) (by decide +kernel) (nat (by omega)) rfl
    · rw [off2]; exact wd (o := 1760) (i := 27) (by decide +kernel) rfl rfl
    · rw [off2, sz2]; exact wd (o := 1768) (i := 28) (by decide +kernel) (nat (by omega)) rfl
    · rw [sz2]
    · show 2 ^ ws.length < _; omega
    · refine Ag.es hv fun t ht ↦ hoo _ (more_sub _ List.mem_cons_self) _ (inRange_lt' ?_)
      rw [Array.length_toList, sz2] at ht
      exact ht
    · exact wd (o := 1776) (i := 25) (by decide +kernel) (nat (by omega)) rfl
    · rw [off2]; exact wd (o := 1784) (i := 21) (by decide +kernel) rfl rfl
    · rw [off2, ← hlo, ← hcs]; exact wd (o := 1792) (i := 25) (by decide +kernel) (nat (by omega)) rfl
    · rw [← hlo, ← hcs]
    · show e.cap < _; omega
    · have := he.aligned
      show e.ptr.toNat % 8 = 0
      omega
    · rw [← hlo, ← hcs]; exact he.wrap
    · rw [← hlo, ← hcs] at hu
      rw [← hlo]
      refine x8_keep (h.lanes u hu) fun t ht ↦ o3 (e.ptr, 192 * e.cap) (List.mem_append_left _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_singleton_self _)) _ ?_
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by simp only; omega)
    · exact wd (o := 1800) (i := 22) (by decide +kernel) (nat (by omega)) rfl
  refine .done _ (.inl ⟨hl3.2.2, x, y, c, sp, bytes, σ2, lines2, B, P, R, L, W, ls, InRound.more_perm H h3 hWb, hm, hww, ?_⟩)
  rw [tmpl_reg hl3 (show Weights.wLast.S0.reg .r13 = some (.var 19) by decide +kernel)]
  show reg st2.data .r13 = _
  rw [reg2 rfl (show Weights.wHigh.S0.reg .r13 = some (.var 19) by decide +kernel)]
  exact h.r13

/-- The value of the ghosts after the first table. -/
abbrev lowGhosts (m : MachineData) (a b1 : BitVec 64) (n b s : Nat) : List (BitVec 64) :=
  [reg m .rbp, reg m .r13, a, BitVec.ofNat 64 n, BitVec.ofNat 64 b, gotAddr "posix_memalign", b1, BitVec.ofNat 64 s]

/-- **The block for the low factors eight at a time, and their copy**: from 5454, with the low factors in the block at `b1`, to 6228. With fewer than eight factors there is no block. -/
theorem low_run (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw') (hl : ∀ b ∈ psRest g, b ∈ σ.live)
    (hp : Placed productsCode k) (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hsz : lo.size ≤ 2 ^ 58) (hn : n < 2 ^ 64)
    (h : InRound rt S σ T pool wp tb cell sc g m0 j r 0 x y c sp bytes [(b1, 24 * lo.size)] σ' lines B P R L ls st.data) (h13 : reg st.data .r13 = BitVec.ofNat 64 (2 ^ 59)) (h12 : reg st.data .r12 = a)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 n) (h15 : reg st.data .r15 = BitVec.ofNat 64 b) (w0 : FW m0 st.data 1472 lo.size) (w1 : FW m0 st.data 1480 b1.toNat) (w2 : FW m0 st.data 1488 lo.size)
    (hlo : EsAt st.data.dmem b1 lo.toList) (hpc : st.pc = Host.addrOf (k + 5454)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' e, EightOk e lo.size → Mid rt S σ T pool wp tb cell sc g m0 j r x y c sp bytes σ'' lines B P R L ls a b1 n b e lo e.cap st'.data → st'.pc = Host.addrOf (k + 6228) → Reaches s0 st' →
      Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st') : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st := by
  have hk := (kept_body H).mp h.walking.kept
  have hdp := H.depth
  have hrs : Weights.low.regions (ghosts m0 (lowGhosts st.data a b1 n b lo.size)) = frameReg m0 :: [(gotAddr "posix_memalign", 8)] := rfl
  have hseen : ∀ r ∈ [(gotAddr "posix_memalign", 8)], Seen S m0 st.data.dmem r := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H hk memalign_sym
  have hpw : [(gotAddr "posix_memalign", 8)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_singleton _ _
  have h8 : Weights.eightsS.eval (Weights.low.envAt k (ghosts m0 (lowGhosts st.data a b1 n b lo.size)) st.data) = BitVec.ofNat 64 (lo.size / 8) := eightsS_eval rfl (by omega)
  refine tmpl_walk H hk hp Weights.wLow hrs hseen hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') ⟨trivial, rfl, trivial⟩ hs
    ⟨fun st1 hl1 hs1 ↦ ?_, fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · simp only [Weights.low, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.walking.kept.rsp.trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
    · exact h12
    · exact h14
    · exact h15
  · simp only [Weights.low, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · rw [base_at (i := 0) hrs rfl, BitVec.add_zero]
      exact got_label hk memalign_sym
    · exact frame_in H hrs (ByteWord.of w1 rfl)
    · exact frame_in H hrs (ByteWord.ofNat w2)
  · rw [List.mem_singleton.mp hp']
    exact base_at (i := 0) hrs rfl
  · -- Fewer than eight factors: no block.
    have e1 : CmpOp.eq.apply .W64 (Weights.eightsS.eval (Weights.low.envAt k (ghosts m0 (lowGhosts st.data a b1 n b lo.size)) st.data)) (BitVec.ofNat 64 0) = true := hl1.2.1.1
    rw [h8] at e1
    have e0 := of_decide_eq_true (cmp_eq (by omega) (by decide) e1).symm
    obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs hseen hpw hl1 (show Weights.wLow.S0.reg .rsp = some (.ptr 0 (8 : Nat)) by decide +kernel) (f' := depth m0) (by omega)
      (lim := [(0, 136, 144), (0, 168, 176), (0, 232, 240)]) (by decide +kernel) (fun p hp' ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'; rcases hp' with rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩)
    have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦ absurd (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'; rcases hp' with rfl | rfl | rfl <;> rfl) hne
    have hoo : OwnSame _ st.data.dmem st1.data.dmem := fun b hb q hq' ↦ hq q (hk.own_stk H hb hq')
    have wd : ∀ {o v : Nat} {y : Sym}, hasWord Weights.low Weights.wLow.S0 0 (o + 8) y = true → y.eval (Weights.low.envAt k (ghosts m0 (lowGhosts st.data a b1 n b lo.size)) st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → FW m0 st1.data o v :=
      fun h1 h2 h3 ↦ by
        have := tmpl_word H hrs hl1 h1
        rwa [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3] at this
    refine cont st1 σ' ⟨64, 0⟩ ⟨by rw [e0], by decide, by decide, by unfold NoWrap; decide⟩ {
      round := h.step H hr hl ((kept_body H).mpr hk1) (tmpl_reg hl1 (show Weights.wLow.S0.reg .rbp = some (.var 18) by decide +kernel)) hf1 (by decide +kernel) (hoo.sub round_sub)
        fun q hq' ↦ hq q fun hx ↦ H.stk_blocks hx (inl_reg hq')
      r13 := (tmpl_reg hl1 (show Weights.wLow.S0.reg .r13 = some (.var 19) by decide +kernel)).trans h13
      r12 := tmpl_reg hl1 (show Weights.wLow.S0.reg .r12 = some (.var 20) by decide +kernel)
      r14 := tmpl_reg hl1 (show Weights.wLow.S0.reg .r14 = some (.lit 64) by decide +kernel)
      r15 := tmpl_reg hl1 (show Weights.wLow.S0.reg .r15 = some (.var 22) by decide +kernel)
      rbx := tmpl_reg hl1 (show Weights.wLow.S0.reg .rbx = some (.var 24) by decide +kernel)
      left := wd (y := .var 21) (by decide +kernel) rfl hn
      eights := wd (y := Weights.eightsS) (by decide +kernel) (h8.trans (by rw [e0])) (by decide)
      size := wd (y := .var 25) (by decide +kernel) rfl (by omega)
      cap := hf1.word (by decide) (by decide) w0
      low := Ag.es hlo fun t ht ↦ hoo _ (more_sub _ (List.mem_singleton_self _)) _ (inRange_lt' (by rwa [Array.length_toList] at ht))
      lanes := fun u hu ↦ absurd hu (Nat.not_lt_zero _) } hl1.2.2 hs1
  -- The block is asked for.
  have e1 : CmpOp.eq.apply .W64 (Weights.eightsS.eval (Weights.low.envAt k (ghosts m0 (lowGhosts st.data a b1 n b lo.size)) st.data)) (BitVec.ofNat 64 0) = false := hl1.2.1.1
  rw [h8] at e1
  have e0 := of_decide_eq_false (cmp_eq (by omega) (by decide) e1).symm
  have hby : Weights.bytesS.eval (Weights.low.envAt k (ghosts m0 (lowGhosts st.data a b1 n b lo.size)) st.data) = BitVec.ofNat 64 (192 * (lo.size / 8)) := bytesS_eval rfl (by omega)
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs hseen hpw hl1 (show Weights.wLow.S1.reg .rsp = some (.ptr 0 (0 : Nat)) by decide +kernel) (f' := depth m0 + 8) (by omega)
    (lim := [(0, 0, 8), (0, 104, 112), (0, 136, 144), (0, 168, 176), (0, 232, 240), (0, 680, 688)]) (by decide +kernel)
    (fun p hp' ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'; rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩)
  have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦
    absurd (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'; rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) hne
  have hoo : OwnSame _ st.data.dmem st1.data.dmem := fun b hb q hq' ↦ hq q (hk.own_stk H hb hq')
  have wd : ∀ {o v : Nat} {y : Sym}, hasWord Weights.low Weights.wLow.S1 0 (o + 8) y = true → y.eval (Weights.low.envAt k (ghosts m0 (lowGhosts st.data a b1 n b lo.size)) st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → FW m0 st1.data o v :=
    fun h1 h2 h3 ↦ by
      have := tmpl_word H hrs hl1 h1
      rwa [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3] at this
  have v160 : FW m0 st1.data 160 n := wd (y := .var 21) (by decide +kernel) rfl hn
  have v128 : FW m0 st1.data 128 (lo.size / 8) := wd (y := Weights.eightsS) (by decide +kernel) h8 (by omega)
  have v224 : FW m0 st1.data 224 lo.size := wd (y := .var 25) (by decide +kernel) rfl (by omega)
  have v96 : FW m0 st1.data 96 (192 * (lo.size / 8)) := wd (y := Weights.bytesS) (by decide +kernel) hby (by omega)
  have v1472 : FW m0 st1.data 1472 lo.size := hf1.word (by decide) (by decide) w0
  -- The registers and the walk after the answer, for the two answers.
  have rg : ∀ {st2 : MachineState}, (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → ∀ {r' : Reg64} {v : Sym}, calleeSaved r' = true → Weights.wLow.S1.reg r' = some v →
      reg st2.data r' = v.eval (Weights.low.envAt k (ghosts m0 (lowGhosts st.data a b1 n b lo.size)) st.data) := fun h1 _ _ h2 h3 ↦ (h1 _ h2).trans (tmpl_reg hl1 h3)
  have after : ∀ {st2 : MachineState} {σ2 : RtState} {own : List (BitVec 64 × Nat)} (q0 : BitVec 64), KeptAt rt S σ T pool wp tb cell sc (depth m0) (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ2 lines own st2.data →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → FW m0 st2.data 672 q0.toNat → FW m0 st2.data 128 (lo.size / 8) → FW m0 st2.data 96 (192 * (lo.size / 8)) → st2.pc = Host.addrOf (k + 5468) → Reaches s0 st2 →
      ((reg st2.data .rax).setWidth 32 ≠ 0 ∨ q0 = 0 → ∀ st3, Reaches st2 st3 → RefusedExit st3 → Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st3) →
      ((reg st2.data .rax).setWidth 32 = 0 → ∀ st3, st3.pc = Host.addrOf (k + 6194) → (∀ r, calleeSaved r = true → r ≠ .r14 → reg st3.data r = reg st2.data r) → reg st3.data .r14 = q0 → reg st3.data .rax = BitVec.ofNat 64 160 →
        reg st3.data .rcx = BitVec.ofNat 64 (lo.size / 8) → KeptAt rt S σ T pool wp tb cell sc (depth m0) (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ2 lines own st3.data → FrSame m0 [] st2.data.dmem st3.data.dmem →
        (∀ q, ¬ scratchRet m0 S q → st3.data.dmem.get? q = st2.data.dmem.get? q) → Reaches s0 st3 → Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st3) →
      Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st2 := by
    intro st2 σ2 own q0 hk2 hreg u672 u128 u96 p2 s2 bad good
    have hrs2 : Weights.given.regions (ghosts m0 [reg st2.data .rbp, reg st2.data .r13, reg st2.data .r12, reg st2.data .rax, reg st2.data .r15, q0, reg st2.data .rbx, BitVec.ofNat 64 (lo.size / 8),
      BitVec.ofNat 64 (192 * (lo.size / 8))]) = frameReg m0 :: [] := rfl
    have hg0 : gf m0 0 = rspOf m0 - BitVec.ofNat 64 (depth m0) := H.gf0
    have t32 := test32 (reg st2.data .rax)
    have t64 := test64 q0
    refine tmpl_walk H hk2 hp Weights.wGiven hrs2 (fun _ hr ↦ by cases hr) .nil p2 (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp')
      (fun _ hp' ↦ by cases hp') ⟨rfl, rfl, trivial, trivial⟩ (.refl st2) ⟨fun st3 hl3 s3 ↦ ?_, fun st3 hl3 s3 ↦ ?_, fun st3 hl3 s3 ↦ ?_, trivial⟩
    · simp only [Weights.given, Weights.cut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl
      · exact (hk2.rsp.trans hg0.symm).trans (frame_ptr H hrs2 0).symm
      all_goals rfl
    · simp only [Weights.given, Weights.cut, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact frame_in H hrs2 (ByteWord.of u672 rfl)
      · exact frame_in H hrs2 (ByteWord.ofNat u128)
      · exact frame_in H hrs2 (ByteWord.ofNat u96)
    · have e2 : (!CmpOp.eq.apply .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true := hl3.2.1.1
      rw [t32] at e2
      refine bad (.inl (by simpa using e2)) st3 s3 (.inl ⟨hl3.2.2.1, ?_⟩)
      rw [tmpl_reg hl3 (show Weights.wGiven.S0.reg .rdi = some (.lit 64) by decide +kernel)]
      show BitVec.ofNat 64 64 ≠ 0
      decide
    · have e2 : CmpOp.eq.apply .W64 (BinOp.apply .and .W64 q0 q0) (BitVec.ofNat 64 0) = true := hl3.2.1.1
      rw [t64] at e2
      refine bad (.inr (of_decide_eq_true e2)) st3 s3 (.inl ⟨hl3.2.2.1, ?_⟩)
      rw [tmpl_reg hl3 (show Weights.wGiven.S1.reg .rdi = some (.lit 64) by decide +kernel)]
      show BitVec.ofNat 64 64 ≠ 0
      decide
    · have e2 : (!CmpOp.eq.apply .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = false := hl3.2.1.2.1
      rw [t32] at e2
      obtain ⟨hk3, hf3, hq3⟩ := tmpl_leaf H hk2 hrs2 (fun _ hr ↦ by cases hr) .nil hl3 (show Weights.wGiven.S2.reg .rsp = some (.ptr 0 (8 : Nat)) by decide +kernel) (f' := depth m0) (by omega) (lim := []) (by decide +kernel)
        (fun _ hp' ↦ by cases hp')
      refine good (by simpa using e2) st3 hl3.2.2 (fun r' h1 h2 ↦ ?_) (tmpl_reg hl3 (show Weights.wGiven.S2.reg .r14 = some (.var 23) by decide +kernel))
        (tmpl_reg hl3 (show Weights.wGiven.S2.reg .rax = some (.lit 160) by decide +kernel)) (tmpl_reg hl3 (show Weights.wGiven.S2.reg .rcx = some (.var 25) by decide +kernel)) hk3 hf3 (fun q hq ↦ hq3 q hq fun _ hp' ↦ by cases hp')
        (s2.trans s3)
      match r', h1, h2 with
      | .rbx, _, _ => exact tmpl_reg hl3 (show Weights.wGiven.S2.reg .rbx = some (.var 24) by decide +kernel)
      | .rbp, _, _ => exact tmpl_reg hl3 (show Weights.wGiven.S2.reg .rbp = some (.var 18) by decide +kernel)
      | .r12, _, _ => exact tmpl_reg hl3 (show Weights.wGiven.S2.reg .r12 = some (.var 20) by decide +kernel)
      | .r13, _, _ => exact tmpl_reg hl3 (show Weights.wGiven.S2.reg .r13 = some (.var 19) by decide +kernel)
      | .r15, _, _ => exact tmpl_reg hl3 (show Weights.wGiven.S2.reg .r15 = some (.var 22) by decide +kernel)
      | .r14, _, h => exact absurd rfl h
  have v672 : FW m0 st1.data 672 (0 : BitVec 64).toNat := wd (v := 0) (y := .lit 0) (by decide +kernel) rfl (by decide)
  refine memalign_step H hpm hSr hk1 hl1.2.2.1 (o := 672) (k := 6) (n := 192 * (lo.size / 8)) ((tmpl_reg hl1 (show Weights.wLow.S1.reg .rdi = some (.ptr 0 ((672 + 8 : Nat) : Int)) by decide +kernel)).trans (frame_ptr H hrs 672)) (by decide)
    (by rw [tmpl_reg hl1 (show Weights.wLow.S1.reg .rsi = some (.lit 64) by decide +kernel)]; rfl) (by decide)
    (by rw [tmpl_reg hl1 (show Weights.wLow.S1.reg .rdx = some Weights.bytesS by decide +kernel), hby, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega) hs1 (fun st2 σ2 hx hk2 ha ↦ ?_) fun st2 σ2 q0 hx hq64 wq hk2 ha ↦ ?_
  · -- The allocation was refused.
    refine after 0 hk2 ha.regs (ha.frame.word rfl (by decide) v672) (ha.frame.word rfl (by decide) v128) (ha.frame.word rfl (by decide) v96) (ha.pc.trans hl1.2.2.2) ha.reach (fun _ st3 s3 he ↦ ?_) fun hx' ↦ absurd hx' hx
    have := ha.answered (fun v ↦ v.setWidth 32 ≠ 0) hx st3 s3
    rw [hl1.2.2.2] at this
    exact .done _ (.inr (lib_stop memalign_called rfl this he))
  · -- The block is there.
    have hq0 : q0 ≠ 0 := (own_live hk2 List.mem_cons_self).2.2.1
    refine after q0 hk2 ha.regs wq (ha.frame.word (by decide) (by decide) v128) (ha.frame.word (by decide) (by decide) v96) (ha.pc.trans hl1.2.2.2) ha.reach (fun hx' ↦ ?_) fun _ st3 p3 r3 r14 rax rcx hk3 hf3 hq3 s3 ↦ ?_
    · rcases hx' with hx' | hx'
      · exact absurd hx hx'
      · exact absurd hx' hq0
    have he : EightOk ⟨q0, lo.size / 8⟩ lo.size := ⟨rfl, hq0, hq64, (own_live hk2 List.mem_cons_self).2.1⟩
    have hbe : (Buf.mk q0 (lo.size / 8)).block 192 = [(q0, 192 * (lo.size / 8))] := by rw [Buf.block, ite_eq_right (by simpa using e0)]
    have hk3' := hk3.perm (cons_perm (g := g) (B := B) (P := P) (R := R) (L := L) (more := [(b1, 24 * lo.size)]) (q0, 192 * (lo.size / 8)))
    have hff : FrSame m0 ((frOf [(0, 0, 8), (0, 104, 112), (0, 136, 144), (0, 168, 176), (0, 232, 240), (0, 680, 688)] ++ [(672, 672 + 8)]) ++ []) st.data.dmem st3.data.dmem := (hf1.trans ha.frame).trans hf3
    have hoa : OwnSame (allBlocks g B P R L [(b1, 24 * lo.size)]) st.data.dmem st3.data.dmem := (hoo.trans ha.blocks).trans fun b hb q hq' ↦ hq3 q (hk2.own_stk H (List.mem_cons_of_mem _ hb) hq')
    have rr : ∀ {r' : Reg64} {v : Sym}, calleeSaved r' = true → r' ≠ .r14 → Weights.wLow.S1.reg r' = some v → reg st3.data r' = v.eval (Weights.low.envAt k (ghosts m0 (lowGhosts st.data a b1 n b lo.size)) st.data) :=
      fun h1 h2 h3 ↦ (r3 _ h1 h2).trans (rg ha.regs h1 h3)
    have wk : ∀ {o v : Nat}, clear ([(672, 672 + 8)] ++ []) o 8 = true → o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st3.data o v := fun h1 h2 h3 ↦ (ha.frame.trans hf3).word h1 h2 h3
    refine lanes_run H hr hl hp he (by show lo.size / 8 < _; omega) (fun st' h' p' s' ↦ cont st' σ2 _ he h' p' s') (lo.size / 8 - 1) 0 st3 (by show 0 + _ = lo.size / 8; omega) p3 {
      round := h.step H hr hl ((kept_body H).mpr (by rw [hbe]; exact hk3')) (rr rfl (by decide) (show Weights.wLow.S1.reg .rbp = some (.var 18) by decide +kernel)) hff (by decide +kernel) (hoa.sub round_sub)
        fun q hq' ↦ ((hq3 q fun hx ↦ H.stk_blocks hx (inl_reg hq')).trans (ha.written q hq' id)).trans (hq q fun hx ↦ H.stk_blocks hx (inl_reg hq'))
      r13 := (rr rfl (by decide) (show Weights.wLow.S1.reg .r13 = some (.var 19) by decide +kernel)).trans h13
      r12 := rr rfl (by decide) (show Weights.wLow.S1.reg .r12 = some (.var 20) by decide +kernel)
      r14 := r14
      r15 := rr rfl (by decide) (show Weights.wLow.S1.reg .r15 = some (.var 22) by decide +kernel)
      rbx := rr rfl (by decide) (show Weights.wLow.S1.reg .rbx = some (.var 24) by decide +kernel)
      left := wk (by decide) (by decide) v160
      eights := wk (by decide) (by decide) v128
      size := wk (by decide) (by decide) v224
      cap := wk (by decide) (by decide) v1472
      low := Ag.es hlo fun t ht ↦ hoa _ (more_sub _ (List.mem_singleton_self _)) _ (inRange_lt' (by rwa [Array.length_toList] at ht))
      lanes := fun u hu ↦ absurd hu (Nat.not_lt_zero _) } (by rw [rax, Nat.mul_zero, Nat.zero_add]) rcx s3

end

public section

variable [Host] {rt : Runtime} {k S Sr Sc : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {rw' : List (BitVec 64 × Nat)} {j r : Nat}

/-- **The next message's weights are built** (`RoundParts.weights`). -/
theorem weights (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw') (hl : ∀ b ∈ psRest g, b ∈ σ.live)
    (hp : Placed productsCode k) (Qe : EqEntry S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0) (hspec : EqTableAbort rt Sc tb cell sc.off) (hSc : 160 ≤ Sc) (hS : eqStack Sc + 3184 ≤ S)
    (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hD : g.D ≤ 60) :
    Part k 5433 (PushedAt rt S σ T pool wp tb cell sc g m0 j r) (At k 6251 (WeightsHere rt S σ T pool wp tb cell sc g m0 j r)) := by
  rintro m ⟨x, y, c, sp, bytes, σ1, lines, B, P, R, L, ls, h⟩
  have h0 := h.round
  have hm := h.more
  have hk := (kept_body H).mp h0.walking.kept
  have hdp := H.depth
  have hpl := h0.point.1
  have hleft := h0.two.1
  obtain ⟨n, hn⟩ : ∃ n, x.s.point.length = n + (r + 2) := ⟨x.s.point.length - (r + 2), by omega⟩
  have hb : lowOf n ≤ n := by unfold lowOf; omega
  -- The three parts of the point.
  obtain ⟨ys, zs, ws, hpt, hyl, hzl, hwl, hW⟩ : ∃ ys zs ws : List E, x.s.point = ys ++ (zs ++ ws) ∧ ys.length = r + 2 ∧ zs.length = lowOf n ∧ ws.length = n - lowOf n ∧ nextWeights x r = ⟨eqTable zs, eqTable ws, lowOf n⟩ := by
    have hd : (x.s.point.drop (r + 2)).length = n := by rw [List.length_drop]; omega
    refine ⟨x.s.point.take (r + 2), (x.s.point.drop (r + 2)).take (lowOf n), (x.s.point.drop (r + 2)).drop (lowOf n), by rw [List.take_append_drop, List.take_append_drop], by rw [List.length_take]; omega,
      by rw [List.length_take, hd]; omega, by rw [List.length_drop, hd], ?_⟩
    unfold nextWeights ProverAsm.Model.Gkr.SplitEq.new
    rw [hd]
    rfl
  have wl : FW m0 m 504 (n + (r + 2)) := by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h0.point.2.1.len
    rwa [hn, show off (gf m0 488) 16 = gf m0 504 from (gf_add m0 488 16).symm] at this
  have wp : FW m0 m 496 P.ptr.toNat := by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h0.point.2.1.ptr
    rwa [show off (gf m0 488) 8 = gf m0 496 from (gf_add m0 488 8).symm] at this
  have hrs : Weights.start.regions (ghosts m0 [reg m .rbp, reg m .r13, BitVec.ofNat 64 r, BitVec.ofNat 64 (n + (r + 2)), P.ptr]) = frameReg m0 :: [] := rfl
  refine tmpl_walk H hk (st := ⟨m, _⟩) hp Weights.wStart hrs (fun _ hr ↦ by cases hr) .nil rfl (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp')
    (fun _ hp' ↦ by cases hp') ⟨trivial, rfl, trivial⟩ (.refl _) ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · simp only [Weights.start, Weights.cut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with (rfl | rfl | rfl) | rfl
    · exact h0.walking.kept.rsp.trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
    · exact h.rbx
  · simp only [Weights.start, Weights.cut, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact frame_in H hrs (ByteWord.ofNat wl)
    · exact frame_in H hrs (ByteWord.of wp rfl)
  · -- The bounds check: at least `r + 2` coordinates.
    exfalso
    have e1 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (n + (r + 2))) (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 r)) = true := hl1.2.1.1
    rw [Lin.add_apply, ← BitVec.ofNat_add] at e1
    have := of_decide_eq_true (cmp_ult (by omega) (by omega) e1).symm
    omega
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs (fun _ hr ↦ by cases hr) .nil hl1 (show Weights.wStart.S1.reg .rsp = some (.ptr 0 (0 : Nat)) by decide +kernel) (f' := depth m0 + 8) (by omega) (lim := [(0, 0, 8)])
    (by decide +kernel) (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact .inl ⟨rfl, by decide⟩)
  have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦ absurd (by rw [List.mem_singleton.mp hp']) hne
  have vlow := lowS_eval (env := Weights.start.envAt k (ghosts m0 [reg m .rbp, reg m .r13, BitVec.ofNat 64 r, BitVec.ofNat 64 (n + (r + 2)), P.ptr]) m) (r := r) (n := n) rfl rfl (by omega)
  have vleft := leftS_eval (env := Weights.start.envAt k (ghosts m0 [reg m .rbp, reg m .r13, BitVec.ofNat 64 r, BitVec.ofNat 64 (n + (r + 2)), P.ptr]) m) (r := r) (n := n) rfl rfl
  have vfrom := fromS_eval (env := Weights.start.envAt k (ghosts m0 [reg m .rbp, reg m .r13, BitVec.ofNat 64 r, BitVec.ofNat 64 (n + (r + 2)), P.ptr]) m) (r := r) rfl
  refine eq_round H hr hl Qe hspec hSc hS h0 hk1 hf1 hq (tmpl_reg hl1 (show Weights.wStart.S1.reg .rbp = some (.var 18) by decide +kernel)) hl1.2.2.1 (o := 1472) (.inl rfl)
    ((tmpl_reg hl1 (show Weights.wStart.S1.reg .rdi = some (.ptr 0 ((1472 + 8 : Nat) : Int)) by decide +kernel)).trans (frame_ptr H hrs 1472)) hpt
    ((tmpl_reg hl1 (show Weights.wStart.S1.reg .rsi = some Weights.fromS by decide +kernel)).trans (by rw [vfrom, hyl]; rfl))
    ((tmpl_reg hl1 (show Weights.wStart.S1.reg .rdx = some Weights.lowS by decide +kernel)).trans (by rw [vlow, hzl])) (by omega) hs1 fun st2 σ2 lines2 b1 p2 h2 r2 w0 w1 w2 hv hb0 hb8 f2 _ s2 ↦ ?_
  have hsz : (eqTable zs).size = 2 ^ zs.length := ProverAsm.Model.Gkr.size_eqTable _
  have hp1 : 2 ^ zs.length ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← hsz] at h2 w0 w2
  refine low_run H hr hl hp hpm hSr (by rw [hsz]; exact hp1) (by omega) h2 (((r2 .r13 rfl).trans (tmpl_reg hl1 (show Weights.wStart.S1.reg .r13 = some (.var 19) by decide +kernel))).trans h.r13)
    (((r2 .r12 rfl).trans (tmpl_reg hl1 (show Weights.wStart.S1.reg .r12 = some Weights.fromS by decide +kernel))).trans vfrom)
    (((r2 .r14 rfl).trans (tmpl_reg hl1 (show Weights.wStart.S1.reg .r14 = some Weights.leftS by decide +kernel))).trans vleft)
    (((r2 .r15 rfl).trans (tmpl_reg hl1 (show Weights.wStart.S1.reg .r15 = some Weights.lowS by decide +kernel))).trans vlow) w0 w1 w2 hv (p2.trans hl1.2.2.2) s2 fun st3 σ3 e he h3 p3 s3 ↦ ?_
  exact high_run H hr hl hp Qe hspec hSc hS he hm hpt hyl hzl (by omega) (by omega) rfl hW rfl ⟨hb0, hb8⟩ (by rw [hzl, hwl, Nat.add_sub_cancel' hb]; exact h3) p3 s3

end

end ProverAsm.Bus.X64.Products.Round

#guard_axioms ProverAsm.Bus.X64.Products.Round.weights
