/-
A worked example for a language model's claim: brute force, the model's forward pass in the counted language
(CompactCheck/LM/Counted.lean). Its bound is brute force's bound, and its length brute force's length.

The service writes the claim's protected module, Protected.LM_<name>, with the model's settings (`cfg`) and the
claim's token sequences (`data`); the weights are never a Lean module.
-/
import Protected.LM_model

namespace Candidate.LMBrute

open CompactCheck.LM

def D : LMChecker := bruteC Protected.LM_model.cfg Protected.LM_model.data

theorem D_sound : LMSoundC D Protected.LM_model.cfg Protected.LM_model.data :=
  bruteC_sound _ _

end Candidate.LMBrute
