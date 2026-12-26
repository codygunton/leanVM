module

public import ProverAsm.Runtime.X64.PoolInit.TurnEntry
public import ProverAsm.Runtime.X64.PoolInit.TurnWalk

/-!
# A turn's walks over std's statics (x86-64)

`TurnEnv` and `TurnWalk` have the turn's heap blocks as the regions a walk may write. Some stretches also write one of
std's private statics: the least stack size (`MIN`), the counter of the thread ids, the thread's `SPAWN_HOOKS`.

- `TurnAt.wfs`, `TurnAt.walks`: the environment and the turn's step with regions from both;
- `StdVals`: the words of std's statics that a turn keeps, those of `SpawnInv`: `ENV_LOCK` free, no hook, the cell of
  `__pthread_get_minstack`'s address; `StdVals.keep`: they stay where their bytes do;
- `min_off`, `counter_off`: `MIN`'s and the counter's bytes are none of theirs.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

@[expose] public section

/-- **The words of std's statics that a turn keeps** (`SpawnInv`). -/
structure StdVals [Kraken.Labels] (tb : BitVec 64) (d : DataMem) : Prop where
  lock : WordAt d (addrOf envLockLabel) 4 0
  hooks : WordAt d (spawnHooksCell tb) 8 0 ∧ ∃ b ≤ 1, WordAt d (spawnHooksCell tb + 8#64) 1 b
  dlsym : ∃ f, WordAt d (addrOf minStackDlsymLabel) 8 f.toNat ∧ (f = 0 ∨ f = 1 ∨ f = addrOf minStackFnLabel)

/-- The statics that hold those words. -/
def ValStatic [Kraken.Labels] (tb q : BitVec 64) : Prop :=
  InRange (addrOf envLockLabel) 12 q ∨ InRange (spawnHooksCell tb) 16 q ∨ InRange (addrOf minStackDlsymLabel) 8 q

end

public section

variable [Kraken.Labels] {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m d d' : MachineData} {Bs R Us : List Topo.Blk}
  {env : Env} {Rs : List (BitVec 64 × Nat)} {Sy : SState}

theorem SpawnInv.vals (h : SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs d) : StdVals tb d.dmem :=
  ⟨h.lock, h.hooks, h.dlsym⟩

theorem ValStatic.std {q : BitVec 64} (h : ValStatic tb q) : StdStatic tb q := by
  rcases h with h | h | h
  · exact ⟨(addrOf envLockLabel, 12), by simp [stdStatics], h⟩
  · exact ⟨(spawnHooksCell tb, 16), by simp [stdStatics], h⟩
  · exact ⟨(addrOf minStackDlsymLabel, 8), by simp [stdStatics], h⟩

/-- **The kept words stay** where their statics' bytes do. -/
theorem StdVals.keep {d d' : DataMem} (h : StdVals tb d) (he : ∀ q, ValStatic tb q → d'.get? q = d.get? q) :
    StdVals tb d' := by
  obtain ⟨h1, ⟨h2, b, hb, h3⟩, f, h4, h5⟩ := h
  exact ⟨word_blk0 (n := 12) (by decide) (by decide) (fun q hq ↦ he q (.inl hq)) h1,
    ⟨word_blk0 (n := 16) (by decide) (by decide) (fun q hq ↦ he q (.inr (.inl hq))) h2, b, hb,
      word_blk (o := 8) (n := 16) (by decide) (by decide) (fun q hq ↦ he q (.inr (.inl hq))) h3⟩, f,
    word_blk0 (n := 8) (by decide) (by decide) (fun q hq ↦ he q (.inr (.inr hq))) h4, h5⟩

/-- `MIN`'s bytes are none of the kept statics'. -/
theorem min_off (hs : SpawnReady Sc σ c P tb m) {q : BitVec 64} (hq : ValStatic tb q) :
    ¬ InRange (addrOf spawnMinLabel) 8 q := by
  have ha := (List.pairwise_cons.1 hs.apart).1
  have hn : ∀ r ∈ stdStatics tb, NoWrap r.1 r.2 := fun r hr ↦ (hs.std r hr).2.1
  have h0 := hn (addrOf spawnMinLabel, 8) (by simp [stdStatics])
  rcases hq with hq | hq | hq
  · exact off_of_apart (ha (addrOf envLockLabel, 12) (by simp)) h0 (hn _ (by simp [stdStatics])) hq
  · exact off_of_apart (ha (spawnHooksCell tb, 16) (by simp)) h0 (hn _ (by simp [stdStatics])) hq
  · exact off_of_apart (ha (addrOf minStackDlsymLabel, 8) (by simp)) h0 (hn _ (by simp [stdStatics])) hq

/-- The counter's bytes are none of the kept statics'. -/
theorem counter_off (hs : SpawnReady Sc σ c P tb m) {q : BitVec 64} (hq : ValStatic tb q) :
    ¬ InRange (addrOf threadIdCounterLabel) 8 q := by
  have ha := (List.pairwise_cons.1 (List.pairwise_cons.1 hs.apart).2).1
  have hn : ∀ r ∈ stdStatics tb, NoWrap r.1 r.2 := fun r hr ↦ (hs.std r hr).2.1
  have h0 := hn (addrOf threadIdCounterLabel, 8) (by simp [stdStatics])
  rcases hq with hq | hq | hq
  · exact off_of_apart (ha (addrOf envLockLabel, 12) (by simp)) h0 (hn _ (by simp [stdStatics])) hq
  · exact off_of_apart (ha (spawnHooksCell tb, 16) (by simp)) h0 (hn _ (by simp [stdStatics])) hq
  · exact off_of_apart (ha (addrOf minStackDlsymLabel, 8) (by simp)) h0 (hn _ (by simp [stdStatics])) hq

/-- **The environment of a stretch of a turn**, its written regions the turn's blocks or std's statics. -/
theorem TurnAt.wfs (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (he : env.regions = ((fb m, 744) :: Us) ++ Rs)
    (hd : env.mem0 = d.dmem) (hro : ∀ r, r ∉ env.roRegions → r < Us.length + 1 + Rs.length → r < Us.length + 1)
    (hU : ∀ b ∈ Us, (b ∈ Bs ∨ b ∈ stdStatics tb) ∧ 0 < b.2)
    (hUU : Us.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hR : ∀ r ∈ Rs, ReadOnly Sc σ c P tb m r) : env.WFRo := by
  have hsz : ∀ b ∈ Us, NoWrap b.1 b.2 ∧ Mapped d.dmem b.1 b.2 := fun b hb ↦ by
    rcases (hU b hb).1 with h1 | h1
    · exact (hi.sized h1).symm
    · exact ⟨(hs.std b h1).2.1, fun t ht ↦ hi.fr.1 _ ((hs.std b h1).1 t ht)⟩
  have hfr : ∀ b ∈ Us, ∀ q, InRange b.1 b.2 q → ¬ scratchRet m (Sc + 736) q ∧ VT Sc σ c P tb m q := fun b hb q hq ↦ by
    rcases (hU b hb).1 with h1 | h1
    · have hn := (hi.blk q ⟨b, h1, hq⟩).1.1
      exact ⟨(new_off h hs hn).1, .inl (.inr (.inr hn))⟩
    · exact ⟨(hs.stdOff q ⟨b, h1, hq⟩).2, .inr ⟨b, h1, hq⟩⟩
  refine wfro_split he (fun r h1 h2 ↦ ?_) (fun x hx ↦ ?_) ?_ fun x hx y hy ↦ ?_
  · rw [List.length_append, List.length_cons] at h2
    rw [List.length_cons]
    exact hro r h1 h2
  · rw [hd]
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨fb_noWrap h.rtp, fb_mapped h.rtp hi.fr.1⟩
      · exact hsz x hx
    · exact ⟨(hR x hx).2.1, fun t ht ↦ hi.fr.1 _ ((hR x hx).2.2.1 t ht)⟩
  · refine List.pairwise_cons.2 ⟨fun b hb ↦ ?_, hUU⟩
    exact apart_of_inRange (show 0 < 744 by decide) (hU b hb).2 (fb_noWrap h.rtp) (hsz b hb).1 fun q hq hq' ↦
      (hfr b hb q hq').1 (fb_sr0 h.rtp hq)
  · have hy' := hR y hy
    rcases List.mem_cons.1 hx with rfl | hx
    · exact apart_of_inRange (show 0 < 744 by decide) hy'.1 (fb_noWrap h.rtp) hy'.2.1 fun q hq hq' ↦
        (hy'.2.2.2 q hq').2 (fb_sr0 h.rtp hq)
    · exact apart_of_inRange (hU x hx).2 hy'.1 (hsz x hx).1 hy'.2.1 fun q hq hq' ↦
        (hy'.2.2.2 q hq').1 (hfr x hx q hq).2

/-- **The turn after such a stretch.** -/
theorem TurnAt.walks (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hwf : env.WFRo)
    (he : env.regions = ((fb m, 744) :: Us) ++ Rs) (hd : env.mem0 = d.dmem)
    (hU : ∀ b ∈ Us, (b ∈ Bs ∨ b ∈ stdStatics tb) ∧ 0 < b.2)
    (hm : Match env Sy d') {sz : List Nat} (hsz : Us.map (·.2) = sz) (hok : turnOk sz Sy.mem = true)
    (hdf : d'.df = false) : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d' :=
  hi.step h hs (by rw [← hd]; exact hm.kept_ro hwf) (walk_same h hwf he hd hm hsz hok)
    (fun _ hq ↦ hq.elim (fun h' ↦ .inl (.inl h')) fun ⟨b, hb, hq⟩ ↦ (hU b hb).1.elim (fun h' ↦ .inr ⟨b, h', hq⟩)
      fun h' ↦ .inl (.inr ⟨b, h', hq⟩)) (hole_walk hm hwf hd) hdf

/-- **The kept statics after a stretch** that has none of them as a region. -/
theorem vals_same (hs : SpawnReady Sc σ c P tb m) (hw : SameOutside d.dmem d'.dmem (WalkW Sc m Us))
    (hU : ∀ q, ValStatic tb q → ¬ InBlks Us q) (hv : StdVals tb d.dmem) : StdVals tb d'.dmem :=
  hv.keep fun q hq ↦ hw q fun hq' ↦ hq'.elim (fun h' ↦ (hs.stdOff q hq.std).1 (.inl h'.1)) (hU q hq)

end

end ProverAsm.Runtime.X64.PoolInit
