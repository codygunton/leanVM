module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Callees
public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Ends
public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.DrawCuts
public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Drops
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Walks
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Bus.X64.TableInputs.Powers
import NativeProver.Transcript.Bytes
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The eight draws and the table of the seven

`draws`: 5423 to 5585. The challenge for the public input is at 928, the table of the seven others in a new block, with its `Vec` at 1344, and the sponge at 960 is past the eight draws.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen got_seen own_live got_own own_nodup own_eq own_apart frOf inRange_lt' RoAt clear)
open ProverAsm.Statement.TranscriptTier (duplexStack DuplexSpec rcSize RcAt duplexed duplexSym FsAt)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- The sponge after `n` draws. -/
def drawn (sp : Sponge) : Nat → Sponge
  | 0 => sp
  | n + 1 => duplexed (drawn sp n)

/-- The challenge with the number `n`. -/
def drawAt (sp : Sponge) (n : Nat) : E := challengeOf (drawn sp (n + 1)).state

/-- The seven challenges after the first. -/
def sevenAt (sp : Sponge) : List E := (List.range 7).map fun i ↦ drawAt sp (i + 1)

/-- The ranges of the frame that the draws write. -/
abbrev drawL : List (Nat × Nat) := [(480, 504), (928, 952), (960, 1200), (1344, 1368)]

end

public section

theorem okFirst : walkOkJ jumps drawCuts cFirst eFirst = true := by decide +kernel
theorem okSix : walkOkJ jumps drawCuts cSix eSix = true := by decide +kernel
theorem okNull : walkOkJ jumps drawCuts cNull eNull = true := by decide +kernel
theorem okBlock : walkOkJ jumps drawCuts cBlock eBlock = true := by decide +kernel
theorem okDraw : ∀ i < 6, walkOkJ jumps drawCuts (cDraw i) (eDraw i) = true := by decide +kernel
theorem limDraw : ∀ i < 6, limOk 168 (eDraw i) = true := by decide
theorem okTable : walkOkJ jumps drawCuts cTable eTable = true := by decide +kernel
theorem okFreeD : walkOkJ jumps drawCuts cFreeD eFreeD = true := by decide +kernel

theorem eqTable_sub : eqTableL ∈ lateSubs := by decide +kernel

theorem drawn_ground {sp : Sponge} (h : sp.ground = none) : ∀ n, (drawn sp n).ground = none
  | 0 => h
  | n + 1 => by
    have := drawn_ground h n
    simp only [drawn, duplexed, duplex, Id.run]
    exact this

/-- The three words of a challenge's bytes. -/
theorem limbs_at {d : DataMem} {a : BitVec 64} {v : E} (h : BytesAt d a v.toBytes) : ∃ u : Nat → BitVec 64, ∀ j < 3, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (u j).toNat := by
  refine ⟨fun j ↦ BitVec.ofNat 64 (wordOf d (a + BitVec.ofNat 64 (8 * j)) 8), fun j hj ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · have := h (8 * j + i) (by have e : v.toBytes.length = 24 := NativeProver.Transcript.length_toBytes v; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
    rfl
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (wordOf_lt_pow _ _ _) (by decide))]

/-- Bytes move with their words. -/
theorem bytes_move {d d' : DataMem} {a b : BitVec 64} {v : E} (h : BytesAt d a v.toBytes) {u : Nat → BitVec 64} (hu : ∀ j < 3, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (u j).toNat)
    (hw : ∀ j < 3, WordAt d' (b + BitVec.ofNat 64 (8 * j)) 8 (u j).toNat) : BytesAt d' b v.toBytes := fun i hi ↦ by
  have h24 : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
  have e1 := (hu (i / 8) (by omega)).byte (i := i % 8) (by omega)
  have e2 := (hw (i / 8) (by omega)).byte (i := i % 8) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at e1 e2
  rw [e2, ← e1]
  exact h i hi

section
variable [Host] {rt : Runtime} {S Sr Sc : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own kp : List (BitVec 64 × Nat)} {k i n : Nat} {s0 st : MachineState} {R : MachineState → Prop} {d0 d d' : DataMem} {p q : BitVec 64} {sp : Sponge} {L : List (Nat × Nat)}

/-- The tag of a sponge with no challenge of a grind. -/
theorem tag_word {a : BitVec 64} (h : FsAt d a sp) (hg : sp.ground = none) : WordAt d a 8 0 :=
  wordAt_of_digits (by decide) fun i hi ↦ (ProverAsm.Transcript.X64Tier.FsAt.tag_zero h hg i hi).trans (by simp)

/-- **The sponge in the frame**, where the code wrote at most its tag, with `0`. -/
theorem fs_keep (h : FsAt d (fr m0 960) sp) (hg : sp.ground = none) (hf : FrSame m0 L d d') (hc : clear L 968 232 = true) (hw : WordAt d' (fr m0 960) 8 0) : FsAt d' (fr m0 960) sp := by
  refine ProverAsm.Transcript.X64Tier.FsAt.retag h hg (fun i hi ↦ (hw.byte hi).trans (by simp)) fun i h1 h2 ↦ ?_
  have := hf.byte (o := 968) (n := 232) (i := i - 8) hc (by omega) (by omega)
  rwa [← fr_add, show 968 + (i - 8) = 960 + i by omega, fr_add] at this

/-- A scalar's bytes in the frame. -/
theorem scalar_keep {v : E} {o : Nat} (h : BytesAt d (fr m0 o) v.toBytes) (hf : FrSame m0 L d d') (hc : clear L o 24 = true) (ho : o + 24 ≤ 2888) : BytesAt d' (fr m0 o) v.toBytes := fun i hi ↦
  (hf.byte hc ho (by rwa [NativeProver.Transcript.length_toBytes] at hi)).trans (h i hi)

/-- **What the draws use**: the contracts of `malloc`, `free`, `duplex` and `eq_table`, the round constants, and the data of `eq_table`. -/
structure DrawUse (rt : Runtime) (S Sr : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (m0 : MachineData) : Prop where
  malloc : MallocSpec rt Sr
  free : FreeSpec rt Sr
  duplex : DuplexSpec
  rc : RoAt S σ T pool wp tb cell sc blocks [] m0 [(TranscriptTier.rcAddr, rcSize)]
  rcAt : RcAt m0.dmem
  eqTable : ProverAsm.Bus.X64.BodyKit.EqTableAbort rt Sr tb cell sc.off
  eq : EqEntry S σ T pool wp tb cell sc blocks [] m0
  low : 160 ≤ Sr
  room : Sr + 4504 ≤ S

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hpl : Placed peCode k) (U : DrawUse rt S Sr σ T pool wp tb cell sc blocks m0)
include H U

local notation "Here'" => Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 drawL d0

/-- **One call of `duplex`**: the challenge at the word `o` of the frame. -/
theorem draw_step (hf : FrSame m0 drawL d0 st.data.dmem) (hs : OwnSame kp d0 st.data.dmem) (hk : ∀ b ∈ kp, b ∈ own) (K : KeptAt rt S σ T pool wp tb cell sc 2944 blocks W m0 σ' lines' own st.data)
    (hpc : st.pc = Kraken.label! duplexL) (hret : retOf st.data = Host.addrOf (k + n)) (hr : Reaches s0 st) {o : Nat} (hdi : reg st.data .rdi = fr m0 o) (hsi : reg st.data .rsi = fr m0 960) (ho : o = 480 ∨ o = 928)
    (hT : FsAt st.data.dmem (fr m0 960) sp) (hg : sp.ground = none)
    (cont : ∀ st', Here' n own kp σ' st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → OwnSame own st.data.dmem st'.data.dmem → (o = 480 → ∀ v : E, BytesAt st.data.dmem (fr m0 928) v.toBytes → BytesAt st'.data.dmem (fr m0 928) v.toBytes) →
      BytesAt st'.data.dmem (fr m0 o) (challengeOf (duplexed sp).state).toBytes → FsAt st'.data.dmem (fr m0 960) (duplexed sp) → WordAt st'.data.dmem (fr m0 960) 8 0 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hroom := U.room
  have hlow := U.low
  refine duplex_step H U.duplex (by show 48 + 120 + 128 + 3000 ≤ S; omega) U.rc U.rcAt K hpc hdi (by omega) hsi (by omega) (by omega) hT hr fun st' K' A hb hT' ↦ ?_
  refine cont st' ⟨A.pc.trans hret, K', frSame_add hf A.frame (by rcases ho with rfl | rfl <;> rfl), hs.trans (A.blocks.sub hk), A.reach⟩ A.regs A.blocks (fun e v hv ↦ ?_) hb hT' (tag_word hT' (drawn_ground hg 1))
  subst e
  exact scalar_keep hv A.frame rfl (by omega)

/-- The state before the draw's store: the challenge with the number `i` of the seven is at 480, those before it are in the block at `p`. -/
structure Seven (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (k : Nat) (s0 : MachineState) (d0 : DataMem)
    (own : List (BitVec 64 × Nat)) (p q : BitVec 64) (sp : Sponge) (σ' : RtState) (i : Nat) (st : MachineState) : Prop where
  here : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 drawL d0 (drawRet i) ((p, 168) :: own) own σ' st
  r15 : reg st.data .r15 = p
  rbx : reg st.data .rbx = q
  r14 : reg st.data .r14 = fr m0 968
  first : BytesAt st.data.dmem (fr m0 928) (drawAt sp 0).toBytes
  now : BytesAt st.data.dmem (fr m0 480) (drawAt sp (i + 1)).toBytes
  before : ∀ j < i, BytesAt st.data.dmem (p + BitVec.ofNat 64 (24 * j)) (drawAt sp (j + 1)).toBytes
  sponge : FsAt st.data.dmem (fr m0 960) (drawn sp (i + 2))
  tag : WordAt st.data.dmem (fr m0 960) 8 0

include hpl

/-- **The store of a draw**: a leaf of a walk that wrote the element `i` of the block. -/
theorem stored (h : Seven rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 own p q sp σ' i st) (hi : i < 7) {E : Env} {e : Exp} {st' : MachineState} (G : Got S m0 [(p, 168)] E k e st.data.dmem s0 st')
    (hl : ∀ r ∈ e.lim, r.1 = 1 → r.2 = (24 * i, 24 * i + 24)) (hb : BytesAt st'.data.dmem (p + BitVec.ofNat 64 (24 * i)) (drawAt sp (i + 1)).toBytes) :
    OwnSame own d0 st'.data.dmem ∧ ∀ j < i + 1, BytesAt st'.data.dmem (p + BitVec.ofNat 64 (24 * j)) (drawAt sp (j + 1)).toBytes := by
  have hm : (p, 168) ∈ (p, 168) :: own := List.mem_cons_self
  obtain ⟨-, hw, -⟩ := own_live h.here.kept hm
  have hw' : p.toNat + 168 ≤ 2 ^ 64 := hw
  have lim : ∀ r ∈ e.lim, r.1 = 1 → ∀ b n, [(p, 168)][0]? = some (b, n) → b = p ∧ r.2.1 = 24 * i ∧ r.2.2 = 24 * i + 24 := fun r hr h1 b n hb ↦ by
    have := Option.some.inj hb
    have h2 := hl r hr h1
    exact ⟨(congrArg Prod.fst this).symm, by rw [h2], by rw [h2]⟩
  refine ⟨h.here.same.trans fun b hc q hq ↦ G.off q (h.here.kept.own_stk H (List.mem_cons_of_mem _ hc) hq) fun r hr h1 b' n hn hx ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨rfl, e1, e2⟩ := lim r hr h1 b' n hn
    rw [e1, e2] at hx
    have := own_eq h.here.kept (List.mem_cons_of_mem _ hc) hm hq ((inRange_iff hw).mpr (by simp only; omega))
    subst this
    exact (List.nodup_cons.mp (own_nodup h.here.kept)).1 hc
  · by_cases hj' : j = i
    · subst hj'; exact hb
    · intro t ht
      have h24 : t < 24 := by rwa [NativeProver.Transcript.length_toBytes] at ht
      have e : p + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 t = p + BitVec.ofNat 64 (24 * j + t) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have en : (p + BitVec.ofNat 64 (24 * j + t)).toNat = p.toNat + (24 * j + t) := toNat_add_ofNat _ _ (by omega)
      rw [← h.before j (by omega) t ht, e]
      refine G.off _ (h.here.kept.own_stk H hm (inRange_lt' (by simp only; omega))) fun r hr h1 b' n hn hx ↦ ?_
      obtain ⟨rfl, e1, e2⟩ := lim r hr h1 b' n hn
      rw [e1, e2, en] at hx
      omega

/-- One draw of the seven. -/
theorem seven_next (hg : sp.ground = none) (h : Seven rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 own p q sp σ' i st) (hi : i < 6)
    (cont : ∀ st', Seven rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 own p q sp σ' (i + 1) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hm : (p, 168) ∈ (p, 168) :: own := List.mem_cons_self
  obtain ⟨u, hu⟩ := limbs_at h.now
  have hu' : ∀ j < 3, WordAt st.data.dmem (fr m0 (480 + 8 * j)) 8 (u j).toNat := fun j hj ↦ by rw [fr_add]; exact hu j hj
  have g3 : ∀ j < 3, ghosts m0 [p, q, u 0, u 1, u 2] (20 + j) = u j := fun j hj ↦ by interval_cases j <;> rfl
  refine go H hpl h.here.kept (okDraw i hi) [p, q, u 0, u 1, u 2] 168 (limDraw i hi) rfl h.here.pc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_seen H h.here.kept hm) (List.pairwise_singleton _ _)
    (.inr ⟨(p, 168), rfl, le_rfl, fun q hq ↦ ⟨(p, 168), hm, hq⟩⟩) h.here.reach ⟨reg_base h.r15 rfl, h.rbx, h.r14.trans (frame_ptr H (rs := [(p, 168)]) rfl 968).symm, trivial⟩ (allOf_append.mpr ⟨fws_in 3 480 20 fun j hj ↦ ?_, h.tag, trivial⟩) rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl
    ⟨fun st' G K ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (ghosts m0 _ (20 + j)).toNat
    rw [g3 j hj]
    exact hu' j hj
  obtain ⟨w0, w1, w2, wt, -⟩ := G.words
  obtain ⟨r1, r2, r3, r4, r5, -⟩ := G.regs
  have hb : BytesAt st'.data.dmem (p + BitVec.ofNat 64 (24 * i)) (drawAt sp (i + 1)).toBytes := bytes_move h.now hu fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    interval_cases j
    · exact w0
    · exact w1
    · exact w2
  obtain ⟨o1, o2⟩ := stored H hpl U h (by omega) G (fun r hr h1 ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · rfl) hb
  have hf : FrSame m0 [(960, 968)] st.data.dmem st'.data.dmem := by
    have := G.frame
    have e : frOf (intoW duplexL (drawRet (i + 1)) (keepD (.ptr 1 0) ++ [(.rdi, fp 480), (.rsi, fp 960)]) (rws 1 (24 * i) 20 3 ++ [fw 960 (.lit 0)]) [(0, 968, 976), (1, 24 * i, 24 * i + 24)]).lim = [(0 - 8, 8 - 8), (960, 968)] := rfl
    rw [e] at this
    exact this.mono rfl
  have hg' := drawn_ground hg (i + 2)
  refine draw_step H U (n := drawRet (i + 1)) (frSame_add h.here.frame hf rfl) o1 (fun _ hb ↦ List.mem_cons_of_mem _ hb) K G.pc.1 G.pc.2 G.reach (r4.trans (frame_ptr H (rs := [(p, 168)]) rfl 480)) (r5.trans (frame_ptr H (rs := [(p, 168)]) rfl 960)) (.inl rfl)
    (fs_keep h.sponge hg' hf rfl wt) hg' fun s2 h2 rr bl c1 c2 c3 c4 ↦ ?_
  refine cont s2 ⟨h2, (rr .r15 rfl).trans (r1.trans (ptr0_eval _ _)), (rr .rbx rfl).trans r2, (rr .r14 rfl).trans (r3.trans (frame_ptr H (rs := [(p, 168)]) rfl 968)), c1 rfl _ (scalar_keep h.first hf rfl (by omega)), c2, fun j hj t ht ↦ ?_, c3, c4⟩
  have h24 : t < 24 := by rwa [NativeProver.Transcript.length_toBytes] at ht
  refine (bl _ hm _ ?_).trans (o2 j hj t ht)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_lt' (by simp only; omega)

end

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
